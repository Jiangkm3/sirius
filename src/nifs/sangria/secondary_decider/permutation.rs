//! Permutation argument for the secondary's relaxed accumulator.
//!
//! Proves z[i] = z[σ(i)] for all i ∈ [0, Z_len), where:
//!   z = [instances | witness]   (concatenated, padded to power of 2)
//!   σ = the public permutation defined by the circuit's copy constraints
//!
//! Method:
//!   1. Sumcheck on Σ_x eq(x, ρ) · (z(x) - z_perm(x)) = 0
//!      where z_perm is the MLE of [z[σ(0)], z[σ(1)], ..., z[σ(N-1)]].
//!   2. Two IPA openings of z (via z_commit):
//!      - At sumcheck challenge point r: gives z(r).
//!      - With permutation-derived b: gives z_perm(r).
//!   3. Cross-opening: ensure z_witness_shifted_commit (used inside z_commit)
//!      is consistent with U.W_commitments[0] (the canonical witness commit).

use halo2_proofs::{
    arithmetic::{CurveAffine, best_multiexp},
    halo2curves::{ff::PrimeFieldBits, group::Curve},
};
use serde::{Deserialize, Serialize};
use tracing::instrument;

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField},
    multilinear::{
        eq_evals_on_hypercube, evaluate_mle,
        mle::eq,
        sumcheck::{sumcheck_prove, sumcheck_verify, SumcheckProof},
    },
    nifs::sangria::{
        ipa::{
            ipa_prove_single_with_generators, ipa_verify_single_with_generators, IpaParams,
            IpaProof,
        },
        VerifyError,
    },
    poseidon::ROTrait,
    util::ScalarToBase,
};

// =====================================================================
// Proof structure
// =====================================================================

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(bound(serialize = "
    C: Serialize,
    C::ScalarExt: Serialize,
"), bound(deserialize = "
    C: Deserialize<'de>,
    C::ScalarExt: Deserialize<'de>,
"))]
pub struct SecondaryPermutationProof<C: CurveAffine> {
    /// Commitment to the witness using SHIFTED generators
    /// (ck[num_instances..num_instances + n_w]).
    pub z_witness_shifted_commit: C,

    /// Sumcheck proof for Σ_x eq(x, ρ) · (z(x) - z_perm(x)) = 0.
    pub sumcheck_proof: SumcheckProof<C::ScalarExt>,

    /// z(r) at the sumcheck's challenge point.
    pub z_at_r: C::ScalarExt,
    /// z_perm(r) = MLE of [z[σ(i)]]_i at the sumcheck's challenge point.
    pub z_perm_at_r: C::ScalarExt,

    /// IPA opening of z_commit at sumcheck point r (standard eq-vector b).
    pub z_opening_at_r: IpaProof<C>,
    /// IPA opening of z_commit against permutation-derived b vector.
    pub z_perm_opening: IpaProof<C>,

    /// Cross-opening to bind z_witness_shifted_commit to U.W_commitments[0].
    pub witness_at_cross: C::ScalarExt,
    pub cross_opening_W: IpaProof<C>,
    pub cross_opening_z_shifted: IpaProof<C>,
}

// =====================================================================
// Parameters
// =====================================================================

#[derive(Clone, Debug)]
pub struct PermutationParams {
    /// log2 of the padded Z length.
    pub k_z: usize,
    /// log2 of the padded witness length.
    pub k_w: usize,
    /// Number of instance values in z (sum of num_io after rm_copy_constraints).
    pub num_instances: usize,
    /// Permutation σ as a flat array. σ[i] = j means z[i] should equal z[j].
    pub permutation: Vec<usize>,
}

// =====================================================================
// Prover
// =====================================================================

#[instrument(name = "prove_secondary_permutation", skip_all)]
pub fn prove_secondary_permutation<C: CurveAffine>(
    params: &PermutationParams,
    instances: &[C::ScalarExt],
    witness_flat: &[C::ScalarExt],
    U_W_commitment: &C,
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> SecondaryPermutationProof<C>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let z_len = 1usize << params.k_z;
    let n_w = 1usize << params.k_w;
    let num_instances = params.num_instances;

    assert!(instances.len() <= num_instances);
    assert!(witness_flat.len() <= n_w);
    assert_eq!(params.permutation.len(), z_len);

    // 1. Build z = [instances | witness], padded with zeros.
    let mut z = vec![C::ScalarExt::ZERO; z_len];
    for (i, v) in instances.iter().enumerate() {
        z[i] = *v;
    }
    for (i, v) in witness_flat.iter().enumerate() {
        z[num_instances + i] = *v;
    }

    let witness_padded: Vec<C::ScalarExt> = {
        let mut w = witness_flat.to_vec();
        w.resize(n_w, C::ScalarExt::ZERO);
        w
    };

    // 2. Build z_perm: z permuted by σ.
    let z_perm: Vec<C::ScalarExt> = (0..z_len).map(|i| z[params.permutation[i]]).collect();

    // 3. Commit witness under SHIFTED generators.
    let shifted_gens = &ipa_params.ck[num_instances..num_instances + n_w];
    let z_witness_shifted_commit: C = best_multiexp(&witness_padded, shifted_gens).to_affine();

    transcript.absorb_point(U_W_commitment);
    transcript.absorb_point(&z_witness_shifted_commit);

    // 4. Derive sumcheck initial randomness ρ.
    let rho: Vec<C::ScalarExt> = (0..params.k_z)
        .map(|_| {
            let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
            transcript.absorb_field(C::scalar_to_base(&c).unwrap());
            c
        })
        .collect();

    // 5. Sumcheck on Σ_x eq(x, ρ) · (z(x) - z_perm(x)) = 0.
    let mut polys = vec![
        eq_evals_on_hypercube(&rho),
        z.clone(),
        z_perm.clone(),
    ];

    let combine = |inputs: &[C::ScalarExt]| -> C::ScalarExt {
        let eq_val = inputs[0];
        let z_val = inputs[1];
        let z_perm_val = inputs[2];
        eq_val * (z_val - z_perm_val)
    };

    let sumcheck_degree = 2;
    let (sumcheck_proof, sumcheck_output) = sumcheck_prove::<C, _>(
        &mut polys,
        sumcheck_degree,
        combine,
        C::ScalarExt::ZERO,
        params.k_z,
        transcript,
    );

    let z_at_r = polys[1][0];
    let z_perm_at_r = polys[2][0];

    // 6. Open z at sumcheck point r (standard eq-vector b).
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);
    let z_gens = &ipa_params.ck[..z_len];

    let z_opening_at_r = ipa_prove_single_with_generators(
        z_gens,
        &ipa_params.aux,
        &z,
        &b_eq,
        transcript,
    );

    // 7. Open z against permutation-derived b.
    let mut sigma_inv = vec![0usize; z_len];
    for (i, &si) in params.permutation.iter().enumerate() {
        sigma_inv[si] = i;
    }
    let b_perm: Vec<C::ScalarExt> = (0..z_len).map(|j| b_eq[sigma_inv[j]]).collect();

    let z_perm_opening =
        ipa_prove_single_with_generators(z_gens, &ipa_params.aux, &z, &b_perm, transcript);

    // 8. Cross-opening: open both U_W and z_witness_shifted at a fresh point.
    let alpha: Vec<C::ScalarExt> = (0..params.k_w)
        .map(|_| {
            let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
            transcript.absorb_field(C::scalar_to_base(&c).unwrap());
            c
        })
        .collect();

    let b_cross = eq_evals_on_hypercube(&alpha);

    let unshifted_gens = &ipa_params.ck[..n_w];
    let cross_opening_W = ipa_prove_single_with_generators(
        unshifted_gens,
        &ipa_params.aux,
        &witness_padded,
        &b_cross,
        transcript,
    );
    let cross_opening_z_shifted = ipa_prove_single_with_generators(
        shifted_gens,
        &ipa_params.aux,
        &witness_padded,
        &b_cross,
        transcript,
    );

    let witness_at_cross = evaluate_mle(&witness_padded, &alpha);

    SecondaryPermutationProof {
        z_witness_shifted_commit,
        sumcheck_proof,
        z_at_r,
        z_perm_at_r,
        z_opening_at_r,
        z_perm_opening,
        witness_at_cross,
        cross_opening_W,
        cross_opening_z_shifted,
    }
}

// =====================================================================
// Verifier
// =====================================================================

#[instrument(name = "verify_secondary_permutation", skip_all)]
pub fn verify_secondary_permutation<C: CurveAffine>(
    params: &PermutationParams,
    instances: &[C::ScalarExt],
    U_W_commitment: &C,
    ipa_params: &IpaParams<C>,
    proof: &SecondaryPermutationProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let z_len = 1usize << params.k_z;
    let n_w = 1usize << params.k_w;
    let num_instances = params.num_instances;

    if params.permutation.len() != z_len {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "permutation length {} != z_len {}",
                params.permutation.len(),
                z_len
            ),
        });
    }

    transcript.absorb_point(U_W_commitment);
    transcript.absorb_point(&proof.z_witness_shifted_commit);

    let rho: Vec<C::ScalarExt> = (0..params.k_z)
        .map(|_| {
            let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
            transcript.absorb_field(C::scalar_to_base(&c).unwrap());
            c
        })
        .collect();

    let sumcheck_output =
        sumcheck_verify::<C>(&proof.sumcheck_proof, C::ScalarExt::ZERO, 2, params.k_z, transcript)?;

    let eq_at_r = eq(&sumcheck_output.challenges, &rho);
    let expected = eq_at_r * (proof.z_at_r - proof.z_perm_at_r);
    if expected != sumcheck_output.final_eval {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "permutation sumcheck endpoint mismatch: expected {:?}, got {:?}",
                expected, sumcheck_output.final_eval
            ),
        });
    }

    // Construct z_commit from public instances + the shifted witness commit.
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

    let z_commit: C =
        (instance_commit.to_curve() + proof.z_witness_shifted_commit.to_curve()).to_affine();

    let z_gens = &ipa_params.ck[..z_len];
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    ipa_verify_single_with_generators(
        z_gens,
        &ipa_params.aux,
        z_commit,
        proof.z_at_r,
        &b_eq,
        &proof.z_opening_at_r,
        transcript,
    )?;

    let mut sigma_inv = vec![0usize; z_len];
    for (i, &si) in params.permutation.iter().enumerate() {
        sigma_inv[si] = i;
    }
    let b_perm: Vec<C::ScalarExt> = (0..z_len).map(|j| b_eq[sigma_inv[j]]).collect();

    ipa_verify_single_with_generators(
        z_gens,
        &ipa_params.aux,
        z_commit,
        proof.z_perm_at_r,
        &b_perm,
        &proof.z_perm_opening,
        transcript,
    )?;

    // Cross-opening: both commitments must produce the same value.
    let alpha: Vec<C::ScalarExt> = (0..params.k_w)
        .map(|_| {
            let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
            transcript.absorb_field(C::scalar_to_base(&c).unwrap());
            c
        })
        .collect();

    let b_cross = eq_evals_on_hypercube(&alpha);
    let unshifted_gens = &ipa_params.ck[..n_w];
    let shifted_gens = &ipa_params.ck[num_instances..num_instances + n_w];

    ipa_verify_single_with_generators(
        unshifted_gens,
        &ipa_params.aux,
        *U_W_commitment,
        proof.witness_at_cross,
        &b_cross,
        &proof.cross_opening_W,
        transcript,
    )?;

    ipa_verify_single_with_generators(
        shifted_gens,
        &ipa_params.aux,
        proof.z_witness_shifted_commit,
        proof.witness_at_cross,
        &b_cross,
        &proof.cross_opening_z_shifted,
        transcript,
    )?;

    Ok(())
}

// =====================================================================
// Tests
// =====================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_proofs::halo2curves::bn256::{Fq, Fr, G1Affine};
    use rand::{rngs::OsRng, RngCore};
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
        let ck = Arc::new(CommitmentKey::<G1Affine>::setup(ck_k, b"perm-test"));
        let params = IpaParams::from_ck(&ck);
        (ck, params)
    }

    /// Build a satisfying (instances, witness, σ) tuple with non-trivial cycles.
    fn build_satisfying(num_instances: usize, k_w: usize) -> (Vec<Fr>, Vec<Fr>, Vec<usize>, usize) {
        let n_w = 1 << k_w;
        let z_len_unpadded = num_instances + n_w;
        let k_z = z_len_unpadded.next_power_of_two().trailing_zeros() as usize;
        let z_len = 1 << k_z;
        let mut rng = OsRng;

        let mut z = vec![Fr::ZERO; z_len];
        for v in z.iter_mut().take(z_len_unpadded) {
            *v = Fr::from(rng.next_u64());
        }

        let mut sigma: Vec<usize> = (0..z_len).collect();

        // Cycle 1 (instance ↔ witness): 0 ↔ num_instances.
        sigma.swap(0, num_instances);
        z[num_instances] = z[0];

        // Cycle 2 (witness ↔ witness): num_instances + 1 ↔ num_instances + 5.
        if num_instances + 5 < z_len_unpadded {
            sigma.swap(num_instances + 1, num_instances + 5);
            z[num_instances + 5] = z[num_instances + 1];
        }

        let instances: Vec<Fr> = z[..num_instances].to_vec();
        let witness: Vec<Fr> = z[num_instances..num_instances + n_w].to_vec();

        (instances, witness, sigma, k_z)
    }

    #[test]
    fn permutation_roundtrip() {
        let num_instances = 2;
        let k_w = 4;
        let n_w = 1 << k_w;
        let (instances, witness, sigma, k_z) = build_satisfying(num_instances, k_w);
        let z_len = 1 << k_z;

        let (_ck, ipa_params) = setup_ck(z_len);
        let U_W_commitment: G1Affine =
            best_multiexp(&witness, &ipa_params.ck[..n_w]).to_affine();

        let params = PermutationParams {
            k_z,
            k_w,
            num_instances,
            permutation: sigma,
        };

        let mut prover_t = fresh_transcript();
        let proof = prove_secondary_permutation::<G1Affine>(
            &params,
            &instances,
            &witness,
            &U_W_commitment,
            &ipa_params,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let result = verify_secondary_permutation::<G1Affine>(
            &params,
            &instances,
            &U_W_commitment,
            &ipa_params,
            &proof,
            &mut verifier_t,
        );

        assert!(result.is_ok(), "honest proof should verify: {:?}", result);
    }

    #[test]
    fn permutation_rejects_tampered_witness_commit() {
        let num_instances = 2;
        let k_w = 4;
        let n_w = 1 << k_w;
        let (instances, witness, sigma, k_z) = build_satisfying(num_instances, k_w);
        let z_len = 1 << k_z;

        let (_ck, ipa_params) = setup_ck(z_len);
        let U_W_commitment_real: G1Affine =
            best_multiexp(&witness, &ipa_params.ck[..n_w]).to_affine();

        let mut fake = witness.clone();
        fake[0] += Fr::ONE;
        let U_W_commitment_fake: G1Affine =
            best_multiexp(&fake, &ipa_params.ck[..n_w]).to_affine();

        let params = PermutationParams {
            k_z,
            k_w,
            num_instances,
            permutation: sigma,
        };

        let mut prover_t = fresh_transcript();
        let proof = prove_secondary_permutation::<G1Affine>(
            &params,
            &instances,
            &witness,
            &U_W_commitment_real,
            &ipa_params,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let result = verify_secondary_permutation::<G1Affine>(
            &params,
            &instances,
            &U_W_commitment_fake,
            &ipa_params,
            &proof,
            &mut verifier_t,
        );

        assert!(result.is_err(), "tampered W commit should fail cross-check");
    }

    #[test]
    fn permutation_identity_case() {
        let num_instances = 2;
        let k_w = 4;
        let n_w = 1 << k_w;
        let mut rng = OsRng;

        let instances: Vec<Fr> = (0..num_instances).map(|_| Fr::from(rng.next_u64())).collect();
        let witness: Vec<Fr> = (0..n_w).map(|_| Fr::from(rng.next_u64())).collect();

        let z_len_unpadded: usize = num_instances + n_w;
        let k_z = z_len_unpadded.next_power_of_two().trailing_zeros() as usize;
        let z_len = 1 << k_z;
        let sigma: Vec<usize> = (0..z_len).collect();

        let (_ck, ipa_params) = setup_ck(z_len);
        let U_W_commitment: G1Affine =
            best_multiexp(&witness, &ipa_params.ck[..n_w]).to_affine();

        let params = PermutationParams {
            k_z,
            k_w,
            num_instances,
            permutation: sigma,
        };

        let mut prover_t = fresh_transcript();
        let proof = prove_secondary_permutation::<G1Affine>(
            &params,
            &instances,
            &witness,
            &U_W_commitment,
            &ipa_params,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let result = verify_secondary_permutation::<G1Affine>(
            &params,
            &instances,
            &U_W_commitment,
            &ipa_params,
            &proof,
            &mut verifier_t,
        );

        assert!(result.is_ok(), "identity σ should verify");
    }
}