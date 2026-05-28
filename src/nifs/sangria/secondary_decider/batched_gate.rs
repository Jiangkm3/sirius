// src/nifs/sangria/secondary_decider/batched_gate.rs

//! Batched gate identity: proves K chunks' gate identities with ONE shared
//! sumcheck (shared ρ, shared final point r) and batched IPA openings.
//!
//! All chunks share: selectors, fixed columns, generators, ρ, final r.
//! Per chunk: witness, E, relaxed-instance challenges/u, commitments.

use halo2_proofs::arithmetic::CurveAffine;
use serde::{Deserialize, Serialize};
use tracing::instrument;

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField, PrimeFieldBits},
    group::Curve,
    multilinear::{eq, eq_evals_on_hypercube, evaluate_mle, sumcheck::SumcheckProof},
    nifs::sangria::{
        accumulator::RelaxedPlonkInstance,
        batched_ipa::{
            batched_ipa_prove, batched_ipa_verify, BatchedIpaInputs, BatchedIpaProof,
            BatchedIpaVerifyInputs,
        },
        batched_sumcheck::{batched_sumcheck_prove, batched_sumcheck_verify},
        ipa::IpaParams,
        secondary_decider::gate::{
            pad_selectors, pad_to, split_witness_columns, squeeze_challenge_vector,
            GateIdentityParams, GateInputs,
        },
        VerifyError, CONSISTENCY_MARKERS_COUNT,
    },
    plonk::PlonkStructure,
    poseidon::ROTrait,
};

/// Per-chunk public data for batched gate identity.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedGateChunkData<C: CurveAffine> {
    pub advice_column_commitments: Vec<C>,
    pub witness_evals: Vec<C::ScalarExt>,
    pub e_eval: C::ScalarExt,
}

/// The batched gate identity proof for K chunks.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedGateProof<C: CurveAffine> {
    pub per_chunk: Vec<BatchedGateChunkData<C>>,
    pub sumcheck_proof: SumcheckProof<C::ScalarExt>,
    pub gate_column_ipas: Vec<BatchedIpaProof<C>>,
    pub gate_e_ipa: BatchedIpaProof<C>,
}

/// Per-chunk inputs the prover gathers before batching.
pub struct BatchedGateChunkInput<C: CurveAffine> {
    pub witness_flat: Vec<C::ScalarExt>,
    pub e_col: Vec<C::ScalarExt>,
    pub challenges: Vec<C::ScalarExt>,
    pub u: C::ScalarExt,
    pub e_commitment: C,
}

/// Build the per-instance poly set for chunk's gate sumcheck.
/// Layout: [eq, W_0..W_{nw-1}, E, sel_0.., fixed_0..].
fn build_instance_polys<C: CurveAffine>(
    eq_poly: &[C::ScalarExt],
    witness_columns: &[Vec<C::ScalarExt>],
    e_col: &[C::ScalarExt],
    selectors_padded: &[Vec<C::ScalarExt>],
    fixed_padded: &[Vec<C::ScalarExt>],
    n: usize,
) -> Vec<Vec<C::ScalarExt>> {
    let mut polys = Vec::with_capacity(2 + witness_columns.len() + selectors_padded.len() + fixed_padded.len());
    polys.push(eq_poly.to_vec());
    for col in witness_columns {
        polys.push(pad_to(col, n));
    }
    polys.push(pad_to(e_col, n));
    for sel in selectors_padded {
        polys.push(sel.clone());
    }
    for fixed in fixed_padded {
        polys.push(fixed.clone());
    }
    polys
}

/// Index layout helper for the instance poly buffer.
struct PolyLayout {
    num_witness: usize,
    num_selectors: usize,
    num_fixed: usize,
}

impl PolyLayout {
    fn eq_idx(&self) -> usize {
        0
    }
    fn witness_range(&self) -> std::ops::Range<usize> {
        1..1 + self.num_witness
    }
    fn e_idx(&self) -> usize {
        1 + self.num_witness
    }
    fn selectors_range(&self) -> std::ops::Range<usize> {
        let start = 2 + self.num_witness;
        start..start + self.num_selectors
    }
    fn fixed_range(&self) -> std::ops::Range<usize> {
        let start = 2 + self.num_witness + self.num_selectors;
        start..start + self.num_fixed
    }
}

// Add to src/nifs/sangria/secondary_decider/batched_gate.rs

/// Prove batched gate identity, taking selectors/fixed directly (no PlonkStructure).
pub fn prove_batched_gate_identity_raw<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    chunks: &[BatchedGateChunkInput<C>],
    chunk_advice_commitments: &[Vec<C>],
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> BatchedGateProof<C>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let k_chunks = chunks.len();
    assert!(k_chunks.is_power_of_two());
    assert_eq!(chunk_advice_commitments.len(), k_chunks);

    let n = 1usize << params.k;
    let num_witness = params.num_witness_cols;

    let selectors_padded = pad_selectors::<C::ScalarExt>(selectors, n);
    let fixed_padded: Vec<Vec<C::ScalarExt>> =
        fixed_columns.iter().map(|f| pad_to(f, n)).collect();

    let layout = PolyLayout {
        num_witness,
        num_selectors: selectors_padded.len(),
        num_fixed: fixed_padded.len(),
    };

    // Phase 1: Absorb ALL chunks' commitments.
    for (chunk, commits) in chunks.iter().zip(chunk_advice_commitments.iter()) {
        for c in commits {
            transcript.absorb_point(c);
        }
        transcript.absorb_point(&chunk.e_commitment);
    }

    // Phase 2: Shared ρ and γ_k.
    let rho = squeeze_challenge_vector::<C>(transcript, params.k);
    let mut gammas = Vec::with_capacity(k_chunks);
    gammas.push(C::ScalarExt::ONE);
    for _ in 1..k_chunks {
        gammas.push(transcript.squeeze(NUM_CHALLENGE_BITS));
    }

    // Phase 3: Per-instance poly sets.
    let eq_poly = eq_evals_on_hypercube(&rho);
    let mut instance_polys: Vec<Vec<Vec<C::ScalarExt>>> = Vec::with_capacity(k_chunks);
    for chunk in chunks {
        let witness_columns =
            split_witness_columns::<C::ScalarExt>(&chunk.witness_flat, num_witness, n);
        let polys = build_instance_polys::<C>(
            &eq_poly, &witness_columns, &chunk.e_col, &selectors_padded, &fixed_padded, n,
        );
        instance_polys.push(polys);
    }

    // Phase 4: Per-instance combine closure.
    let per_chunk_challenges: Vec<Vec<C::ScalarExt>> =
        chunks.iter().map(|c| c.challenges.clone()).collect();
    let per_chunk_u: Vec<C::ScalarExt> = chunks.iter().map(|c| c.u).collect();
    let gate_minus_e = params.gate_minus_e.clone();

    let witness_range = layout.witness_range();
    let e_idx = layout.e_idx();
    let sel_range = layout.selectors_range();
    let fixed_range = layout.fixed_range();
    let eq_idx = layout.eq_idx();

    let combine = move |k: usize, buf: &[C::ScalarExt]| -> C::ScalarExt {
        let eq_val = buf[eq_idx];
        let witness_vals = &buf[witness_range.clone()];
        let e_val = buf[e_idx];
        let selector_vals = &buf[sel_range.clone()];
        let fixed_vals = &buf[fixed_range.clone()];

        let gate_val = gate_minus_e(&GateInputs {
            witness_at_point: witness_vals,
            e_at_point: e_val,
            challenges: &per_chunk_challenges[k],
            u: per_chunk_u[k],
            selectors_at_point: selector_vals,
            fixed_at_point: fixed_vals,
        });

        eq_val * gate_val
    };

    // Phase 5: Batched sumcheck.
    let claimed_sums = vec![C::ScalarExt::ZERO; k_chunks];
    let sumcheck_degree = params.gate_degree + 1;
    let (sumcheck_proof, sumcheck_output, final_values) = batched_sumcheck_prove::<C>(
        &mut instance_polys, &gammas, sumcheck_degree, combine, &claimed_sums, params.k, transcript,
    );

    // Phase 6: Per-chunk evals at shared r.
    let mut per_chunk = Vec::with_capacity(k_chunks);
    for (k, commits) in chunk_advice_commitments.iter().enumerate() {
        let witness_evals: Vec<C::ScalarExt> =
            layout.witness_range().map(|idx| final_values[k][idx]).collect();
        let e_eval = final_values[k][layout.e_idx()];
        per_chunk.push(BatchedGateChunkData {
            advice_column_commitments: commits.clone(),
            witness_evals,
            e_eval,
        });
    }

    // Phase 7: Batched IPAs at shared r.
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    // Pre-split all chunks' witness columns once.
    let all_witness_columns: Vec<Vec<Vec<C::ScalarExt>>> = chunks
        .iter()
        .map(|chunk| split_witness_columns::<C::ScalarExt>(&chunk.witness_flat, num_witness, n))
        .collect();

    let gate_column_ipas: Vec<BatchedIpaProof<C>> = (0..num_witness)
        .map(|col_idx| {
            let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
            let inputs = BatchedIpaInputs {
                generators: gens,
                aux: &ipa_params.aux,
                f_chunks: all_witness_columns
                    .iter()
                    .map(|cols| cols[col_idx].clone())
                    .collect(),
                b_chunks: (0..k_chunks).map(|_| b_eq.clone()).collect(),
                commits: chunk_advice_commitments
                    .iter()
                    .map(|c| c[col_idx])
                    .collect(),
                values: per_chunk.iter().map(|c| c.witness_evals[col_idx]).collect(),
            };
            batched_ipa_prove(&inputs, transcript)
        })
        .collect();

    let gate_e_ipa = {
        let gens = &ipa_params.ck[..n];
        let inputs = BatchedIpaInputs {
            generators: gens,
            aux: &ipa_params.aux,
            f_chunks: chunks.iter().map(|c| pad_to(&c.e_col, n)).collect(),
            b_chunks: (0..k_chunks).map(|_| b_eq.clone()).collect(),
            commits: chunks.iter().map(|c| c.e_commitment).collect(),
            values: per_chunk.iter().map(|c| c.e_eval).collect(),
        };
        batched_ipa_prove(&inputs, transcript)
    };

    BatchedGateProof { per_chunk, sumcheck_proof, gate_column_ipas, gate_e_ipa }
}

/// Verify batched gate identity, taking selectors/fixed directly.
pub fn verify_batched_gate_identity_raw<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    proof: &BatchedGateProof<C>,
    per_chunk_instances: &[RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>],
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let k_chunks = proof.per_chunk.len();
    assert!(k_chunks.is_power_of_two());
    assert_eq!(per_chunk_instances.len(), k_chunks);

    let n = 1usize << params.k;
    let num_witness = params.num_witness_cols;

    // Phase 1: Reconstruction + absorb.
    for (k, chunk) in proof.per_chunk.iter().enumerate() {
        let U = &per_chunk_instances[k];
        if U.W_commitments.len() != 1 {
            return Err(VerifyError::OpeningFailed {
                error: "expected 1 W_commitment".into(),
            });
        }
        check_reconstruction::<C>(
            &chunk.advice_column_commitments,
            &U.W_commitments[0],
            num_witness,
        )?;
    }

    for (k, chunk) in proof.per_chunk.iter().enumerate() {
        for c in &chunk.advice_column_commitments {
            transcript.absorb_point(c);
        }
        transcript.absorb_point(&per_chunk_instances[k].E_commitment);
    }

    // Phase 2: Re-derive ρ, γ_k.
    let rho = squeeze_challenge_vector::<C>(transcript, params.k);
    let mut gammas = Vec::with_capacity(k_chunks);
    gammas.push(C::ScalarExt::ONE);
    for _ in 1..k_chunks {
        gammas.push(transcript.squeeze(NUM_CHALLENGE_BITS));
    }

    // Phase 3: Verify batched sumcheck.
    let claimed_sums = vec![C::ScalarExt::ZERO; k_chunks];
    let sumcheck_degree = params.gate_degree + 1;
    let sumcheck_output = batched_sumcheck_verify::<C>(
        &proof.sumcheck_proof, &gammas, &claimed_sums, sumcheck_degree, params.k, transcript,
    )?;

    // Phase 4: Endpoint check.
    let eq_at_r = eq(&sumcheck_output.challenges, &rho);
    let selectors_padded = pad_selectors::<C::ScalarExt>(selectors, n);
    let selectors_at_point: Vec<C::ScalarExt> = selectors_padded
        .iter()
        .map(|sel| evaluate_mle(sel, &sumcheck_output.challenges))
        .collect();
    let fixed_at_point: Vec<C::ScalarExt> = fixed_columns
        .iter()
        .map(|f| evaluate_mle(&pad_to(f, n), &sumcheck_output.challenges))
        .collect();

    let mut endpoint = C::ScalarExt::ZERO;
    for (k, chunk) in proof.per_chunk.iter().enumerate() {
        let U = &per_chunk_instances[k];
        let gate_val = (params.gate_minus_e)(&GateInputs {
            witness_at_point: &chunk.witness_evals,
            e_at_point: chunk.e_eval,
            challenges: &U.challenges,
            u: U.u,
            selectors_at_point: &selectors_at_point,
            fixed_at_point: &fixed_at_point,
        });
        endpoint += gammas[k] * eq_at_r * gate_val;
    }

    if endpoint != sumcheck_output.final_eval {
        return Err(VerifyError::OpeningFailed {
            error: "batched gate endpoint mismatch".into(),
        });
    }

    // Phase 5: Verify batched IPAs.
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    for col_idx in 0..num_witness {
        let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
        let inputs = BatchedIpaVerifyInputs {
            generators: gens,
            aux: &ipa_params.aux,
            b_chunks: (0..k_chunks).map(|_| b_eq.clone()).collect(),
            commits: proof
                .per_chunk
                .iter()
                .map(|c| c.advice_column_commitments[col_idx])
                .collect(),
            values: proof.per_chunk.iter().map(|c| c.witness_evals[col_idx]).collect(),
        };
        batched_ipa_verify(&inputs, &proof.gate_column_ipas[col_idx], transcript)?;
    }

    {
        let gens = &ipa_params.ck[..n];
        let inputs = BatchedIpaVerifyInputs {
            generators: gens,
            aux: &ipa_params.aux,
            b_chunks: (0..k_chunks).map(|_| b_eq.clone()).collect(),
            commits: per_chunk_instances.iter().map(|U| U.E_commitment).collect(),
            values: proof.per_chunk.iter().map(|c| c.e_eval).collect(),
        };
        batched_ipa_verify(&inputs, &proof.gate_e_ipa, transcript)?;
    }

    Ok(())
}

/// Prove batched gate identity for K chunks.
#[instrument(name = "prove_batched_gate_identity", skip_all)]
pub fn prove_batched_gate_identity<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    chunks: &[BatchedGateChunkInput<C>],
    chunk_advice_commitments: &[Vec<C>],
    S: &PlonkStructure<C::ScalarExt>,
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> BatchedGateProof<C>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let selectors: Vec<Vec<bool>> = S.selectors.iter().map(|s| s.iter().map(|&b| b).collect()).collect();
    let fixed_columns = &S.fixed_columns;
    prove_batched_gate_identity_raw(params, chunks, chunk_advice_commitments, &selectors, fixed_columns, ipa_params, transcript)
}

/// Verify batched gate identity for K chunks.
#[instrument(name = "verify_batched_gate_identity", skip_all)]
pub fn verify_batched_gate_identity<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    proof: &BatchedGateProof<C>,
    per_chunk_instances: &[RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>],
    S: &PlonkStructure<C::ScalarExt>,
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let selectors: Vec<Vec<bool>> = S.selectors.iter().map(|s| s.iter().map(|&b| b).collect()).collect();
    let fixed_columns = &S.fixed_columns;
    verify_batched_gate_identity_raw(params, proof, per_chunk_instances, &selectors, fixed_columns, ipa_params, transcript)
}

/// Reconstruction check: per-column commitments must sum to the combined
/// witness commitment. (Same logic as gate.rs's check_reconstruction.)
fn check_reconstruction<C: CurveAffine>(
    column_commitments: &[C],
    combined: &C,
    num_witness: usize,
) -> Result<(), VerifyError> {
    if column_commitments.len() != num_witness {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "expected {} column commitments, got {}",
                num_witness,
                column_commitments.len()
            ),
        });
    }
    let sum: C::CurveExt = column_commitments.iter().map(|c| c.to_curve()).sum();
    if sum.to_affine() != *combined {
        return Err(VerifyError::OpeningFailed {
            error: "column commitments do not reconstruct combined commitment".into(),
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_proofs::{arithmetic::best_multiexp, halo2curves::bn256::{Fq, Fr, G1Affine}};
    use std::sync::Arc;

    use crate::{
        commitment::CommitmentKey,
        nifs::sangria::{
            accumulator::{RelaxedPlonkInstance, SCInstancesHashAcc},
            ipa::IpaParams,
            secondary_decider::gate::{GateIdentityParams, GateInputs},
        },
        poseidon::{PoseidonRO, ROPair},
    };

    type RO = <PoseidonRO<5, 4> as ROPair<Fq>>::OffCircuit;

    fn fresh_transcript() -> RO {
        let constants = <RO as ROTrait<Fq>>::Constants::new(10, 60);
        <RO as ROTrait<Fq>>::new(constants)
    }

    /// CK big enough for num_witness columns of length n.
    fn setup_ck(num_witness: usize, n: usize) -> (Arc<CommitmentKey<G1Affine>>, IpaParams<G1Affine>) {
        let total = num_witness * n;
        let ck_k = total.next_power_of_two().trailing_zeros() as usize;
        let ck = Arc::new(CommitmentKey::<G1Affine>::setup(ck_k, b"batched-gate-test"));
        let params = IpaParams::from_ck(&ck);
        (ck, params)
    }

    /// Build a satisfying RELAXED trace for gate `q · (a · b - c) = E`, fresh (u=1, E=0).
    /// Returns column-major witness_flat, e_col, selectors, fixed, num_witness, n.
    /// `seed_offset` varies the random witness across chunks.
    fn build_satisfying_trace_data(
        k: usize,
        seed_offset: u64,
    ) -> (Vec<Fr>, Vec<Fr>, Vec<Vec<bool>>, Vec<Vec<Fr>>, usize, usize) {
        let n = 1 << k;
        let num_witness = 3; // a, b, c

        // Deterministic pseudo-random from seed_offset so chunks differ but are reproducible.
        let mut state = seed_offset.wrapping_add(0x9E3779B97F4A7C15);
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            Fr::from(state)
        };

        let mut a = Vec::with_capacity(n);
        let mut b = Vec::with_capacity(n);
        let mut c = Vec::with_capacity(n);
        let mut q = Vec::with_capacity(n);

        for i in 0..n {
            let ai = next();
            let bi = next();
            let qi_bool = i % 2 == 0;
            let ci = if qi_bool { ai * bi } else { next() };
            a.push(ai);
            b.push(bi);
            c.push(ci);
            q.push(qi_bool);
        }

        let witness_flat: Vec<Fr> = a.iter().chain(b.iter()).chain(c.iter()).copied().collect();
        let e_col = vec![Fr::ZERO; n];
        let selectors = vec![q];
        let fixed_columns: Vec<Vec<Fr>> = vec![];

        (witness_flat, e_col, selectors, fixed_columns, num_witness, n)
    }

    fn build_relaxed_instance(
        witness_flat: &[Fr],
        e_col: &[Fr],
        ck: &CommitmentKey<G1Affine>,
    ) -> RelaxedPlonkInstance<G1Affine, { CONSISTENCY_MARKERS_COUNT }> {
        let w_commit = ck.commit(witness_flat).unwrap();
        let e_commit = ck.commit(e_col).unwrap();
        RelaxedPlonkInstance::<G1Affine, { CONSISTENCY_MARKERS_COUNT }> {
            W_commitments: vec![w_commit],
            consistency_markers: [Fr::ZERO; CONSISTENCY_MARKERS_COUNT],
            challenges: vec![],
            E_commitment: e_commit,
            u: Fr::ONE,
            step_circuit_instances_hash_accumulator: SCInstancesHashAcc::None,
        }
    }

    fn gate_evaluator() -> Arc<dyn Fn(&GateInputs<'_, Fr>) -> Fr + Send + Sync> {
        Arc::new(|inputs: &GateInputs<'_, Fr>| -> Fr {
            let a = inputs.witness_at_point[0];
            let b = inputs.witness_at_point[1];
            let c = inputs.witness_at_point[2];
            let q = inputs.selectors_at_point[0];
            q * (a * b - c) - inputs.e_at_point
        })
    }

    /// Build per-chunk inputs + advice commitments + instances for K chunks.
    fn build_k_chunks(
        k: usize,
        k_chunks: usize,
        ipa_params: &IpaParams<G1Affine>,
        ck: &CommitmentKey<G1Affine>,
    ) -> (
        Vec<BatchedGateChunkInput<G1Affine>>,
        Vec<Vec<G1Affine>>,
        Vec<RelaxedPlonkInstance<G1Affine, { CONSISTENCY_MARKERS_COUNT }>>,
        Vec<Vec<bool>>,
        Vec<Vec<Fr>>,
    ) {
        let n = 1 << k;
        let mut chunk_inputs = Vec::with_capacity(k_chunks);
        let mut chunk_commits = Vec::with_capacity(k_chunks);
        let mut instances = Vec::with_capacity(k_chunks);
        let mut shared_selectors = None;
        let mut shared_fixed = None;

        for chunk_idx in 0..k_chunks {
            let (witness_flat, e_col, selectors, fixed_columns, num_witness, _n) =
                build_satisfying_trace_data(k, chunk_idx as u64 + 1);

            // Selectors and fixed are the SAME structure across chunks
            // (same circuit). The first chunk's are the shared ones.
            if shared_selectors.is_none() {
                shared_selectors = Some(selectors.clone());
                shared_fixed = Some(fixed_columns.clone());
            }

            let U = build_relaxed_instance(&witness_flat, &e_col, ck);

            // Per-column commitments.
            let witness_columns =
                split_witness_columns::<Fr>(&witness_flat, num_witness, n);
            let advice_commits: Vec<G1Affine> = witness_columns
                .iter()
                .enumerate()
                .map(|(col_idx, col)| {
                    let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
                    best_multiexp(col, gens).to_affine()
                })
                .collect();

            chunk_inputs.push(BatchedGateChunkInput {
                witness_flat,
                e_col,
                challenges: U.challenges.clone(),
                u: U.u,
                e_commitment: U.E_commitment,
            });
            chunk_commits.push(advice_commits);
            instances.push(U);
        }

        (
            chunk_inputs,
            chunk_commits,
            instances,
            shared_selectors.unwrap(),
            shared_fixed.unwrap(),
        )
    }

    fn run_batched_gate_test(k_chunks: usize, k: usize) {
        let num_witness = 3;
        let n = 1 << k;
        let (ck, ipa_params) = setup_ck(num_witness, n);

        let (chunk_inputs, chunk_commits, instances, selectors, fixed) =
            build_k_chunks(k, k_chunks, &ipa_params, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3, // q·a·b has per-variable degree 3
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        let proof = prove_batched_gate_identity_raw::<G1Affine>(
            &params,
            &chunk_inputs,
            &chunk_commits,
            &selectors,
            &fixed,
            &ipa_params,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let result = verify_batched_gate_identity_raw::<G1Affine>(
            &params,
            &proof,
            &instances,
            &selectors,
            &fixed,
            &ipa_params,
            &mut verifier_t,
        );

        assert!(
            result.is_ok(),
            "batched gate verify failed for K={}, k={}: {:?}",
            k_chunks,
            k,
            result
        );
    }

    #[test]
    fn batched_gate_k2() {
        run_batched_gate_test(2, 4);
    }

    #[test]
    fn batched_gate_k4() {
        run_batched_gate_test(4, 4);
    }

    #[test]
    fn batched_gate_k2_larger() {
        run_batched_gate_test(2, 6);
    }

    #[test]
    fn batched_gate_k8() {
        run_batched_gate_test(8, 4);
    }

    #[test]
    fn batched_gate_rejects_tampered_eval() {
        let num_witness = 3;
        let k = 4;
        let n = 1 << k;
        let (ck, ipa_params) = setup_ck(num_witness, n);

        let (chunk_inputs, chunk_commits, instances, selectors, fixed) =
            build_k_chunks(k, 2, &ipa_params, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        let mut proof = prove_batched_gate_identity_raw::<G1Affine>(
            &params, &chunk_inputs, &chunk_commits, &selectors, &fixed, &ipa_params, &mut prover_t,
        );

        // Tamper chunk 1's first witness eval.
        proof.per_chunk[1].witness_evals[0] += Fr::ONE;

        let mut verifier_t = fresh_transcript();
        let result = verify_batched_gate_identity_raw::<G1Affine>(
            &params, &proof, &instances, &selectors, &fixed, &ipa_params, &mut verifier_t,
        );

        assert!(result.is_err(), "tampered eval should be rejected");
    }

    #[test]
    fn batched_gate_rejects_bad_witness() {
        let num_witness = 3;
        let k = 4;
        let n = 1 << k;
        let (ck, ipa_params) = setup_ck(num_witness, n);

        let (mut chunk_inputs, mut chunk_commits, mut instances, selectors, fixed) =
            build_k_chunks(k, 2, &ipa_params, &ck);

        // Corrupt chunk 0's witness BEFORE the proof (violates gate at a row).
        chunk_inputs[0].witness_flat[0] += Fr::ONE;
        // Recompute chunk 0's commitments + instance to be consistent with the
        // corrupted witness (so it's a genuine bad-witness, not a commitment mismatch).
        let witness_columns =
            split_witness_columns::<Fr>(&chunk_inputs[0].witness_flat, num_witness, n);
        chunk_commits[0] = witness_columns
            .iter()
            .enumerate()
            .map(|(col_idx, col)| {
                let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
                best_multiexp(col, gens).to_affine()
            })
            .collect();
        instances[0].W_commitments[0] = ck.commit(&chunk_inputs[0].witness_flat).unwrap();

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        let prove_result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            prove_batched_gate_identity_raw::<G1Affine>(
                &params, &chunk_inputs, &chunk_commits, &selectors, &fixed, &ipa_params, &mut prover_t,
            )
        }));

        match prove_result {
            Ok(proof) => {
                let mut verifier_t = fresh_transcript();
                let result = verify_batched_gate_identity_raw::<G1Affine>(
                    &params, &proof, &instances, &selectors, &fixed, &ipa_params, &mut verifier_t,
                );
                assert!(result.is_err(), "bad witness should be rejected");
            }
            Err(_) => { /* debug-mode consistency panic; acceptable */ }
        }
    }

    #[test]
    fn batched_gate_rejects_swapped_columns() {
        let num_witness = 3;
        let k = 4;
        let n = 1 << k;
        let (ck, ipa_params) = setup_ck(num_witness, n);

        let (chunk_inputs, chunk_commits, instances, selectors, fixed) =
            build_k_chunks(k, 2, &ipa_params, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        let mut proof = prove_batched_gate_identity_raw::<G1Affine>(
            &params, &chunk_inputs, &chunk_commits, &selectors, &fixed, &ipa_params, &mut prover_t,
        );

        // Swap chunk 0's column-0 and column-1 commitments + evals.
        // Sum is unchanged (reconstruction passes) but IPA openings break,
        // since each column's data is bound to its own generator slice.
        proof.per_chunk[0].advice_column_commitments.swap(0, 1);
        proof.per_chunk[0].witness_evals.swap(0, 1);

        let mut verifier_t = fresh_transcript();
        let result = verify_batched_gate_identity_raw::<G1Affine>(
            &params, &proof, &instances, &selectors, &fixed, &ipa_params, &mut verifier_t,
        );

        assert!(result.is_err(), "swapped columns should break IPA verification");
    }
}