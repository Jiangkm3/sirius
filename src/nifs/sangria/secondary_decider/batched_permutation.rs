// src/nifs/sangria/secondary_decider/batched_permutation.rs

//! Batched permutation: K chunks' permutation arguments combined into ONE
//! shared sumcheck (shared ρ, shared r, shared α, shared γ) plus batched IPAs.
//!
//! All chunks share the same σ (same circuit). Per chunk: z polynomial,
//! witness, commitments, and the evaluations at the shared points.

use halo2_proofs::arithmetic::{best_multiexp, CurveAffine};
use serde::{Deserialize, Serialize};
use tracing::instrument;

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField, PrimeFieldBits},
    group::Curve,
    multilinear::{eq_evals_on_hypercube, evaluate_mle, mle::eq, sumcheck::SumcheckProof},
    nifs::sangria::{
        batched_ipa::{
            batched_ipa_prove, batched_ipa_verify, BatchedIpaInputs, BatchedIpaProof,
            BatchedIpaVerifyInputs,
        },
        batched_sumcheck::{batched_sumcheck_prove, batched_sumcheck_verify},
        ipa::IpaParams,
        secondary_decider::PermutationParams,
        VerifyError,
    },
    poseidon::ROTrait,
    util::ScalarToBase,
};

// =====================================================================
// Public structures
// =====================================================================

/// Per-chunk public data for batched permutation.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedPermChunkData<C: CurveAffine> {
    pub z_witness_shifted_commit: C,
    pub z_at_r: C::ScalarExt,
    pub z_perm_at_r: C::ScalarExt,
    pub witness_at_cross: C::ScalarExt,
}

/// The batched permutation proof for K chunks.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedPermProof<C: CurveAffine> {
    pub per_chunk: Vec<BatchedPermChunkData<C>>,
    pub sumcheck_proof: SumcheckProof<C::ScalarExt>,
    pub z_triple_ipa: BatchedIpaProof<C>,
    pub cross_ipa: BatchedIpaProof<C>,
}

/// Per-chunk inputs gathered by the caller before batched proving.
pub struct BatchedPermChunkInput<C: CurveAffine> {
    pub instances: Vec<C::ScalarExt>,
    pub witness_flat: Vec<C::ScalarExt>,
    pub u_w_commitment: C,
}

// =====================================================================
// Helpers (mirror the per-chunk permutation's helpers)
// =====================================================================

fn build_sigma_inv(permutation: &[usize]) -> Vec<usize> {
    let n = permutation.len();
    let mut sigma_inv = vec![0usize; n];
    for (i, &si) in permutation.iter().enumerate() {
        sigma_inv[si] = i;
    }
    sigma_inv
}

fn build_b_perm<F: PrimeField>(b_eq: &[F], sigma_inv: &[usize]) -> Vec<F> {
    (0..b_eq.len()).map(|j| b_eq[sigma_inv[j]]).collect()
}

fn build_b_shifted_cross<F: PrimeField>(
    b_cross: &[F],
    z_len: usize,
    num_instances: usize,
) -> Vec<F> {
    let mut v = vec![F::ZERO; z_len];
    for (i, &val) in b_cross.iter().enumerate() {
        if num_instances + i < z_len {
            v[num_instances + i] = val;
        }
    }
    v
}

fn build_b_triple<F: PrimeField>(
    b_eq: &[F],
    b_perm: &[F],
    b_shifted_cross: &[F],
    gamma: F,
) -> Vec<F> {
    let gamma_sq = gamma * gamma;
    b_eq.iter()
        .zip(b_perm.iter())
        .zip(b_shifted_cross.iter())
        .map(|((eq, perm), sc)| *eq + gamma * *perm + gamma_sq * *sc)
        .collect()
}

fn reconstruct_z_commit<C: CurveAffine>(
    instances: &[C::ScalarExt],
    num_instances: usize,
    z_witness_shifted_commit: &C,
    ipa_params: &IpaParams<C>,
) -> C {
    let mut padded_instances = vec![C::ScalarExt::ZERO; num_instances];
    for (i, v) in instances.iter().enumerate() {
        padded_instances[i] = *v;
    }
    let instance_commit: C = if num_instances > 0 {
        let instance_gens = &ipa_params.ck[..num_instances];
        best_multiexp(&padded_instances, instance_gens).to_affine()
    } else {
        C::identity()
    };
    (instance_commit.to_curve() + z_witness_shifted_commit.to_curve()).to_affine()
}

fn squeeze_challenge_vector<C: CurveAffine>(
    transcript: &mut impl ROTrait<C::Base>,
    k: usize,
) -> Vec<C::ScalarExt>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    (0..k)
        .map(|_| {
            let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
            transcript.absorb_field(C::scalar_to_base(&c).unwrap());
            c
        })
        .collect()
}

fn squeeze_single<C: CurveAffine>(transcript: &mut impl ROTrait<C::Base>) -> C::ScalarExt
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
    transcript.absorb_field(C::scalar_to_base(&c).unwrap());
    c
}

fn build_z_and_witness<C: CurveAffine>(
    params: &PermutationParams,
    instances: &[C::ScalarExt],
    witness_flat: &[C::ScalarExt],
    z_len: usize,
    n_w: usize,
) -> (Vec<C::ScalarExt>, Vec<C::ScalarExt>, Vec<C::ScalarExt>) {
    let mut z = vec![C::ScalarExt::ZERO; z_len];
    for (i, v) in instances.iter().enumerate() {
        z[i] = *v;
    }
    for (i, v) in witness_flat.iter().enumerate() {
        z[params.num_instances + i] = *v;
    }
    let mut witness_padded = witness_flat.to_vec();
    witness_padded.resize(n_w, C::ScalarExt::ZERO);
    let z_perm: Vec<C::ScalarExt> =
        (0..z_len).map(|i| z[params.permutation[i]]).collect();
    (z, z_perm, witness_padded)
}

// =====================================================================
// Prover
// =====================================================================

#[instrument(name = "prove_batched_secondary_permutation", skip_all)]
pub fn prove_batched_secondary_permutation<C: CurveAffine>(
    params: &PermutationParams,
    chunks: &[BatchedPermChunkInput<C>],
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> BatchedPermProof<C>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let k_chunks = chunks.len();
    assert!(k_chunks.is_power_of_two() && k_chunks > 0);

    let z_len = 1usize << params.k_z;
    let n_w = 1usize << params.k_w;
    let num_instances = params.num_instances;
    assert_eq!(params.permutation.len(), z_len);

    // ----------------------------------------------------------------
    // Phase 1: Build z, z_perm, witness_padded for each chunk.
    //          Commit z_witness_shifted for each chunk.
    // ----------------------------------------------------------------
    let mut zs: Vec<Vec<C::ScalarExt>> = Vec::with_capacity(k_chunks);
    let mut z_perms: Vec<Vec<C::ScalarExt>> = Vec::with_capacity(k_chunks);
    let mut witnesses_padded: Vec<Vec<C::ScalarExt>> = Vec::with_capacity(k_chunks);
    let mut z_witness_shifted_commits: Vec<C> = Vec::with_capacity(k_chunks);

    let shifted_gens = &ipa_params.ck[num_instances..num_instances + n_w];
    for chunk in chunks {
        assert!(chunk.instances.len() <= num_instances);
        assert!(chunk.witness_flat.len() <= n_w);

        let (z, z_perm, witness_padded) = build_z_and_witness::<C>(
            params, &chunk.instances, &chunk.witness_flat, z_len, n_w,
        );
        let z_witness_shifted_commit: C =
            best_multiexp(&witness_padded, shifted_gens).to_affine();

        zs.push(z);
        z_perms.push(z_perm);
        witnesses_padded.push(witness_padded);
        z_witness_shifted_commits.push(z_witness_shifted_commit);
    }

    // ----------------------------------------------------------------
    // Phase 2: Absorb all chunks' commitments.
    // ----------------------------------------------------------------
    for (chunk, zws) in chunks.iter().zip(z_witness_shifted_commits.iter()) {
        transcript.absorb_point(&chunk.u_w_commitment);
        transcript.absorb_point(zws);
    }

    // ----------------------------------------------------------------
    // Phase 3: Squeeze shared ρ and γ_k for sumcheck batching.
    // ----------------------------------------------------------------
    let rho = squeeze_challenge_vector::<C>(transcript, params.k_z);

    let mut gammas_sumcheck = Vec::with_capacity(k_chunks);
    gammas_sumcheck.push(C::ScalarExt::ONE);
    for _ in 1..k_chunks {
        gammas_sumcheck.push(transcript.squeeze(NUM_CHALLENGE_BITS));
    }

    // ----------------------------------------------------------------
    // Phase 4: Build per-instance poly sets and run batched sumcheck.
    //   instance_polys[k] = [eq, z_k, z_perm_k]
    //   combine: eq · (z - z_perm)  (uniform across instances)
    //   claimed sum: 0 for each
    // ----------------------------------------------------------------
    let eq_poly = eq_evals_on_hypercube(&rho);
    let mut instance_polys: Vec<Vec<Vec<C::ScalarExt>>> = (0..k_chunks)
        .map(|k| vec![eq_poly.clone(), zs[k].clone(), z_perms[k].clone()])
        .collect();

    let combine = |_k: usize, buf: &[C::ScalarExt]| -> C::ScalarExt {
        buf[0] * (buf[1] - buf[2])
    };

    let claimed_sums = vec![C::ScalarExt::ZERO; k_chunks];
    let (sumcheck_proof, sumcheck_output, final_values) = batched_sumcheck_prove::<C>(
        &mut instance_polys,
        &gammas_sumcheck,
        2, // degree
        combine,
        &claimed_sums,
        params.k_z,
        transcript,
    );

    // Per-chunk z_at_r and z_perm_at_r come from final_values[k][1] and [2].
    let z_at_r_per_chunk: Vec<C::ScalarExt> =
        (0..k_chunks).map(|k| final_values[k][1]).collect();
    let z_perm_at_r_per_chunk: Vec<C::ScalarExt> =
        (0..k_chunks).map(|k| final_values[k][2]).collect();

    // ----------------------------------------------------------------
    // Phase 5: Absorb per-chunk evals, derive shared α, witness_at_cross_k, γ.
    // ----------------------------------------------------------------
    for k in 0..k_chunks {
        transcript.absorb_field(C::scalar_to_base(&z_at_r_per_chunk[k]).unwrap());
        transcript.absorb_field(C::scalar_to_base(&z_perm_at_r_per_chunk[k]).unwrap());
    }

    let alpha = squeeze_challenge_vector::<C>(transcript, params.k_w);

    let witness_at_cross_per_chunk: Vec<C::ScalarExt> = witnesses_padded
        .iter()
        .map(|w| evaluate_mle(w, &alpha))
        .collect();

    for v in &witness_at_cross_per_chunk {
        transcript.absorb_field(C::scalar_to_base(v).unwrap());
    }

    let gamma = squeeze_single::<C>(transcript);

    // ----------------------------------------------------------------
    // Phase 6: Build SHARED b vectors (same for all chunks).
    // ----------------------------------------------------------------
    let sigma_inv = build_sigma_inv(&params.permutation);
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);
    let b_perm = build_b_perm(&b_eq, &sigma_inv);
    let b_cross = eq_evals_on_hypercube(&alpha);
    let b_shifted_cross = build_b_shifted_cross(&b_cross, z_len, num_instances);
    let b_triple = build_b_triple(&b_eq, &b_perm, &b_shifted_cross, gamma);

    // Per-chunk v_triple_k and z_commit_k.
    let gamma_sq = gamma * gamma;
    let v_triple_per_chunk: Vec<C::ScalarExt> = (0..k_chunks)
        .map(|k| {
            z_at_r_per_chunk[k]
                + gamma * z_perm_at_r_per_chunk[k]
                + gamma_sq * witness_at_cross_per_chunk[k]
        })
        .collect();

    let z_commit_per_chunk: Vec<C> = (0..k_chunks)
        .map(|k| {
            reconstruct_z_commit::<C>(
                &chunks[k].instances,
                num_instances,
                &z_witness_shifted_commits[k],
                ipa_params,
            )
        })
        .collect();

    // ----------------------------------------------------------------
    // Phase 7: Batched IPA on z_triple (shared b_triple, different f, commit, value).
    // ----------------------------------------------------------------
    let z_triple_ipa = {
        let inputs = BatchedIpaInputs {
            generators: &ipa_params.ck[..z_len],
            aux: &ipa_params.aux,
            f_chunks: zs.clone(),
            b_chunks: (0..k_chunks).map(|_| b_triple.clone()).collect(),
            commits: z_commit_per_chunk.clone(),
            values: v_triple_per_chunk.clone(),
        };
        batched_ipa_prove(&inputs, transcript)
    };

    // ----------------------------------------------------------------
    // Phase 8: Batched IPA on cross (shared b_cross, different witness commits/values).
    // ----------------------------------------------------------------
    let cross_ipa = {
        let inputs = BatchedIpaInputs {
            generators: &ipa_params.ck[..n_w],
            aux: &ipa_params.aux,
            f_chunks: witnesses_padded.clone(),
            b_chunks: (0..k_chunks).map(|_| b_cross.clone()).collect(),
            commits: chunks.iter().map(|c| c.u_w_commitment).collect(),
            values: witness_at_cross_per_chunk.clone(),
        };
        batched_ipa_prove(&inputs, transcript)
    };

    let per_chunk: Vec<BatchedPermChunkData<C>> = (0..k_chunks)
        .map(|k| BatchedPermChunkData {
            z_witness_shifted_commit: z_witness_shifted_commits[k],
            z_at_r: z_at_r_per_chunk[k],
            z_perm_at_r: z_perm_at_r_per_chunk[k],
            witness_at_cross: witness_at_cross_per_chunk[k],
        })
        .collect();

    BatchedPermProof {
        per_chunk,
        sumcheck_proof,
        z_triple_ipa,
        cross_ipa,
    }
}

// =====================================================================
// Verifier
// =====================================================================

/// Verifier inputs for one chunk's batched permutation.
pub struct BatchedPermChunkVerifyInput<C: CurveAffine> {
    pub instances: Vec<C::ScalarExt>,
    pub u_w_commitment: C,
}

#[instrument(name = "verify_batched_secondary_permutation", skip_all)]
pub fn verify_batched_secondary_permutation<C: CurveAffine>(
    params: &PermutationParams,
    proof: &BatchedPermProof<C>,
    chunk_inputs: &[BatchedPermChunkVerifyInput<C>],
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let k_chunks = proof.per_chunk.len();
    if k_chunks == 0 || !k_chunks.is_power_of_two() || chunk_inputs.len() != k_chunks {
        return Err(VerifyError::OpeningFailed {
            error: "batched perm: bad chunk count".into(),
        });
    }

    let z_len = 1usize << params.k_z;
    let n_w = 1usize << params.k_w;
    let num_instances = params.num_instances;

    if params.permutation.len() != z_len {
        return Err(VerifyError::OpeningFailed {
            error: "permutation length mismatch".into(),
        });
    }

    // ----------------------------------------------------------------
    // Phase 1: Absorb commitments (mirror prover).
    // ----------------------------------------------------------------
    for (chunk_in, pc) in chunk_inputs.iter().zip(proof.per_chunk.iter()) {
        transcript.absorb_point(&chunk_in.u_w_commitment);
        transcript.absorb_point(&pc.z_witness_shifted_commit);
    }

    // ----------------------------------------------------------------
    // Phase 2: Derive ρ, γ_k.
    // ----------------------------------------------------------------
    let rho = squeeze_challenge_vector::<C>(transcript, params.k_z);
    let mut gammas_sumcheck = Vec::with_capacity(k_chunks);
    gammas_sumcheck.push(C::ScalarExt::ONE);
    for _ in 1..k_chunks {
        gammas_sumcheck.push(transcript.squeeze(NUM_CHALLENGE_BITS));
    }

    // ----------------------------------------------------------------
    // Phase 3: Verify batched sumcheck. Claimed sums all zero.
    // ----------------------------------------------------------------
    let claimed_sums = vec![C::ScalarExt::ZERO; k_chunks];
    let sumcheck_output = batched_sumcheck_verify::<C>(
        &proof.sumcheck_proof,
        &gammas_sumcheck,
        &claimed_sums,
        2,
        params.k_z,
        transcript,
    )?;

    // ----------------------------------------------------------------
    // Phase 4: Endpoint check.
    //   final_eval == Σ_k γ_k · eq(r, ρ) · (z_at_r_k - z_perm_at_r_k)
    // ----------------------------------------------------------------
    let eq_at_r = eq(&sumcheck_output.challenges, &rho);
    let endpoint: C::ScalarExt = proof
        .per_chunk
        .iter()
        .zip(gammas_sumcheck.iter())
        .map(|(pc, g)| *g * eq_at_r * (pc.z_at_r - pc.z_perm_at_r))
        .sum();

    if endpoint != sumcheck_output.final_eval {
        return Err(VerifyError::OpeningFailed {
            error: "batched perm sumcheck endpoint mismatch".into(),
        });
    }

    // ----------------------------------------------------------------
    // Phase 5: Re-derive α, witness_at_cross_k, γ.
    // ----------------------------------------------------------------
    for pc in &proof.per_chunk {
        transcript.absorb_field(C::scalar_to_base(&pc.z_at_r).unwrap());
        transcript.absorb_field(C::scalar_to_base(&pc.z_perm_at_r).unwrap());
    }

    let alpha = squeeze_challenge_vector::<C>(transcript, params.k_w);

    for pc in &proof.per_chunk {
        transcript.absorb_field(C::scalar_to_base(&pc.witness_at_cross).unwrap());
    }

    let gamma = squeeze_single::<C>(transcript);

    // ----------------------------------------------------------------
    // Phase 6: Build shared b vectors.
    // ----------------------------------------------------------------
    let sigma_inv = build_sigma_inv(&params.permutation);
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);
    let b_perm = build_b_perm(&b_eq, &sigma_inv);
    let b_cross = eq_evals_on_hypercube(&alpha);
    let b_shifted_cross = build_b_shifted_cross(&b_cross, z_len, num_instances);
    let b_triple = build_b_triple(&b_eq, &b_perm, &b_shifted_cross, gamma);

    // Per-chunk v_triple and z_commit.
    let gamma_sq = gamma * gamma;
    let v_triple_per_chunk: Vec<C::ScalarExt> = proof
        .per_chunk
        .iter()
        .map(|pc| pc.z_at_r + gamma * pc.z_perm_at_r + gamma_sq * pc.witness_at_cross)
        .collect();
    let z_commit_per_chunk: Vec<C> = chunk_inputs
        .iter()
        .zip(proof.per_chunk.iter())
        .map(|(ci, pc)| {
            reconstruct_z_commit::<C>(
                &ci.instances,
                num_instances,
                &pc.z_witness_shifted_commit,
                ipa_params,
            )
        })
        .collect();

    // ----------------------------------------------------------------
    // Phase 7: Verify batched z-triple IPA.
    // ----------------------------------------------------------------
    {
        let inputs = BatchedIpaVerifyInputs {
            generators: &ipa_params.ck[..z_len],
            aux: &ipa_params.aux,
            b_chunks: (0..k_chunks).map(|_| b_triple.clone()).collect(),
            commits: z_commit_per_chunk,
            values: v_triple_per_chunk,
        };
        batched_ipa_verify(&inputs, &proof.z_triple_ipa, transcript)?;
    }

    // ----------------------------------------------------------------
    // Phase 8: Verify batched cross IPA.
    // ----------------------------------------------------------------
    {
        let inputs = BatchedIpaVerifyInputs {
            generators: &ipa_params.ck[..n_w],
            aux: &ipa_params.aux,
            b_chunks: (0..k_chunks).map(|_| b_cross.clone()).collect(),
            commits: chunk_inputs.iter().map(|c| c.u_w_commitment).collect(),
            values: proof.per_chunk.iter().map(|pc| pc.witness_at_cross).collect(),
        };
        batched_ipa_verify(&inputs, &proof.cross_ipa, transcript)?;
    }

    Ok(())
}

// =====================================================================
// Tests
// =====================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_proofs::halo2curves::bn256::{Fq, Fr, G1Affine};
    use std::sync::Arc;

    use crate::{
        commitment::CommitmentKey,
        poseidon::{PoseidonRO, ROPair},
    };

    type RO = <PoseidonRO<5, 4> as ROPair<Fq>>::OffCircuit;

    fn fresh_transcript() -> RO {
        let constants = <RO as ROTrait<Fq>>::Constants::new(10, 60);
        <RO as ROTrait<Fq>>::new(constants)
    }

    fn setup_ck(z_len: usize) -> (Arc<CommitmentKey<G1Affine>>, IpaParams<G1Affine>) {
        let ck_k = z_len.next_power_of_two().trailing_zeros() as usize;
        let ck = Arc::new(CommitmentKey::<G1Affine>::setup(ck_k, b"batched-perm-test"));
        let params = IpaParams::from_ck(&ck);
        (ck, params)
    }

    /// Build a satisfying chunk: random witness, σ with two cycles (one
    /// instance↔witness, one witness↔witness). σ is SHARED across all chunks
    /// (same circuit), only the witness/instances differ.
    fn build_chunk(
        num_instances: usize,
        n_w: usize,
        z_len: usize,
        sigma: &[usize],
        seed: u64,
    ) -> (Vec<Fr>, Vec<Fr>) {
        let mut state = seed.wrapping_add(0x9E3779B97F4A7C15);
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            Fr::from(state)
        };

        let mut z = vec![Fr::ZERO; z_len];
        for v in z.iter_mut().take(num_instances + n_w) {
            *v = next();
        }
        // Apply σ-induced equalities: for each i where σ[i] != i, set z[i] = z[σ[i]].
        // Simplest: pick a representative for each cycle and propagate.
        let mut visited = vec![false; z_len];
        for i in 0..z_len {
            if visited[i] {
                continue;
            }
            // Walk the cycle, record the representative's value.
            let mut j = i;
            let rep = z[i];
            loop {
                visited[j] = true;
                z[j] = rep;
                j = sigma[j];
                if j == i {
                    break;
                }
            }
        }

        let instances: Vec<Fr> = z[..num_instances].to_vec();
        let witness: Vec<Fr> = z[num_instances..num_instances + n_w].to_vec();
        (instances, witness)
    }

    fn build_test_sigma(num_instances: usize, n_w: usize, z_len: usize) -> Vec<usize> {
        let mut sigma: Vec<usize> = (0..z_len).collect();
        // Cycle: instance 0 ↔ witness 0 (== z position num_instances).
        sigma.swap(0, num_instances);
        // Cycle: witness 1 ↔ witness 5.
        if num_instances + 5 < num_instances + n_w {
            sigma.swap(num_instances + 1, num_instances + 5);
        }
        sigma
    }

    fn run_batched_perm_test(k_chunks: usize) {
        let num_instances = 2;
        let k_w = 4;
        let n_w = 1 << k_w;
        let z_len_unpadded: usize = num_instances + n_w;
        let k_z = z_len_unpadded.next_power_of_two().trailing_zeros() as usize;
        let z_len = 1 << k_z;

        let sigma = build_test_sigma(num_instances, n_w, z_len);
        let (_ck, ipa_params) = setup_ck(z_len);

        let params = PermutationParams {
            k_z,
            k_w,
            num_instances,
            permutation: sigma.clone(),
        };

        let mut chunk_inputs = Vec::with_capacity(k_chunks);
        let mut verify_inputs = Vec::with_capacity(k_chunks);
        for k in 0..k_chunks {
            let (instances, witness) =
                build_chunk(num_instances, n_w, z_len, &sigma, k as u64 + 1);
            let u_w_commitment: G1Affine =
                best_multiexp(&witness, &ipa_params.ck[..n_w]).to_affine();

            verify_inputs.push(BatchedPermChunkVerifyInput {
                instances: instances.clone(),
                u_w_commitment,
            });
            chunk_inputs.push(BatchedPermChunkInput {
                instances,
                witness_flat: witness,
                u_w_commitment,
            });
        }

        let mut prover_t = fresh_transcript();
        let proof = prove_batched_secondary_permutation::<G1Affine>(
            &params,
            &chunk_inputs,
            &ipa_params,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let result = verify_batched_secondary_permutation::<G1Affine>(
            &params,
            &proof,
            &verify_inputs,
            &ipa_params,
            &mut verifier_t,
        );

        assert!(
            result.is_ok(),
            "batched perm verify failed for K={}: {:?}",
            k_chunks,
            result
        );
    }

    #[test]
    fn batched_perm_k2() {
        run_batched_perm_test(2);
    }

    #[test]
    fn batched_perm_k4() {
        run_batched_perm_test(4);
    }

    #[test]
    fn batched_perm_k8() {
        run_batched_perm_test(8);
    }

    #[test]
    fn batched_perm_rejects_tampered_eval() {
        let num_instances = 2;
        let k_w = 4;
        let n_w = 1 << k_w;
        let z_len_unpadded: usize = num_instances + n_w;
        let k_z = z_len_unpadded.next_power_of_two().trailing_zeros() as usize;
        let z_len = 1 << k_z;

        let sigma = build_test_sigma(num_instances, n_w, z_len);
        let (_ck, ipa_params) = setup_ck(z_len);

        let params = PermutationParams {
            k_z, k_w, num_instances, permutation: sigma.clone(),
        };

        let k_chunks = 2;
        let mut chunk_inputs = Vec::with_capacity(k_chunks);
        let mut verify_inputs = Vec::with_capacity(k_chunks);
        for k in 0..k_chunks {
            let (instances, witness) = build_chunk(num_instances, n_w, z_len, &sigma, k as u64 + 1);
            let u_w_commitment: G1Affine = best_multiexp(&witness, &ipa_params.ck[..n_w]).to_affine();
            verify_inputs.push(BatchedPermChunkVerifyInput {
                instances: instances.clone(), u_w_commitment,
            });
            chunk_inputs.push(BatchedPermChunkInput {
                instances, witness_flat: witness, u_w_commitment,
            });
        }

        let mut prover_t = fresh_transcript();
        let mut proof = prove_batched_secondary_permutation::<G1Affine>(
            &params, &chunk_inputs, &ipa_params, &mut prover_t,
        );

        // Tamper.
        proof.per_chunk[1].witness_at_cross += Fr::ONE;

        let mut verifier_t = fresh_transcript();
        let result = verify_batched_secondary_permutation::<G1Affine>(
            &params, &proof, &verify_inputs, &ipa_params, &mut verifier_t,
        );
        assert!(result.is_err());
    }
}