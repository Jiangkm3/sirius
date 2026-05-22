// src/nifs/sangria/hyrax_decider/gate.rs (corrected)

//! Plain-IPA-based gate identity prover/verifier for the secondary circuit.
//!
//! The secondary's witness `W.W[0]` is a flat vector of length `num_advice * n`,
//! representing `num_advice` columns of length `n` each. The Pedersen commit
//! `U.W_commitments[0]` covers this flat vector against generators `[0, num_advice*n)`.
//!
//! We split this into per-column commitments using disjoint generator slices:
//!   advice_column_commits[i] = Σ_j W.W[0][i*n + j] · G_{i*n + j}
//!   Σ_i advice_column_commits[i] = U.W_commitments[0]   (reconstruction check)
//!
//! Each per-column commitment is opened via plain IPA at sumcheck's final point.
//! The b vector is eq_evals_on_hypercube(challenges), giving MLE evaluation.

use std::sync::Arc;

use halo2_proofs::{
    arithmetic::{best_multiexp, CurveAffine},
    halo2curves::{ff::PrimeFieldBits, group::Group},
    plonk::{Any, Column},
};
use serde::{Deserialize, Serialize};
use tracing::instrument;

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField},
    group::Curve,
    multilinear::{
        eq_evals_on_hypercube, evaluate_mle,
        mle::eq,
        sumcheck::{SumcheckProof, sumcheck_prove, sumcheck_verify},
    },
    nifs::sangria::{
        CONSISTENCY_MARKERS_COUNT, VerifyError, accumulator::{RelaxedPlonkInstance, RelaxedPlonkTrace}, ipa::{
            IpaParams, IpaProof, ipa_prove_single_with_generators, ipa_verify_single_with_generators
        }, secondary_decider::{PermutationParams, eval_expr::CompiledGate}
    },
    plonk::{PlonkStructure, permutation::PermutationData},
    polynomial::{Expression, expression::QueryIndexContext},
    poseidon::ROTrait,
    util::ScalarToBase,
};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecondaryGateProof<C: CurveAffine> {
    /// Per-column Pedersen commits for advice columns (using offset generators).
    pub advice_column_commitments: Vec<C>,

    pub sumcheck_proof: SumcheckProof<C::ScalarExt>,

    pub witness_evals: Vec<C::ScalarExt>,
    pub e_eval: C::ScalarExt,

    pub witness_openings: Vec<IpaProof<C>>,
    pub e_opening: IpaProof<C>,
}

pub struct GateInputs<'a, F> {
    pub witness_at_point: &'a [F],
    pub e_at_point: F,
    pub challenges: &'a [F],
    pub u: F,
    pub selectors_at_point: &'a [F],
    pub fixed_at_point: &'a [F],
}

pub struct GateIdentityParams<F: PrimeField> {
    /// log2 of the per-column hypercube size. So n_per_column = 2^k.
    pub k: usize,
    pub gate_degree: usize,
    pub num_witness_cols: usize,
    pub gate_minus_e: Arc<dyn Fn(&GateInputs<'_, F>) -> F + Send + Sync>,
}

// =====================================================================
// Building GateIdentityParams from a PlonkStructure
// =====================================================================

/// Build `GateIdentityParams` from a `PlonkStructure`.
///
/// The `gate_minus_e` closure walks the homogenized gate expression
/// (the same one used by your folding code) and evaluates it at a
/// multilinear point.
///
/// Assumption: all queries have rotation 0 (no rotations on the secondary).
/// Lookups are not supported in this version — if your secondary has
/// lookups, this needs extension.
pub fn build_gate_identity_params<F: PrimeField + Send + Sync>(
    S: &PlonkStructure<F>,
    k: usize,
) -> GateIdentityParams<F> {
    let num_witness_cols = S.num_advice_columns;
    let ctx = QueryIndexContext::from(S);
    let num_selectors = ctx.num_selectors;
    let num_fixed = ctx.num_fixed;

    let homogeneous = S.custom_gates_lookup_compressed.homogeneous();
    let gate_expr = homogeneous;
    let gate_degree = per_variable_degree(&gate_expr);

    // Pre-compile the gate expression to bytecode.
    let compiled = Arc::new(CompiledGate::compile(
        &gate_expr,
        num_selectors,
        num_fixed,
        num_witness_cols,
    ));

    let gate_minus_e: Arc<dyn Fn(&GateInputs<'_, F>) -> F + Send + Sync> = {
        let compiled = compiled.clone();
        Arc::new(move |inputs: &GateInputs<'_, F>| -> F {
            let gate_val = compiled.evaluate(
                inputs.witness_at_point,
                inputs.selectors_at_point,
                inputs.fixed_at_point,
                inputs.challenges,
                inputs.u,
            );
            gate_val - inputs.e_at_point
        })
    };

    GateIdentityParams {
        k,
        gate_degree,
        num_witness_cols,
        gate_minus_e,
    }
}

// =====================================================================
// Building PermutationParams from a PlonkStructure
// =====================================================================

/// Build PermutationParams for the secondary's permutation argument.
///
/// Assumes the PermutationData has been rm_copy_constraints'd so only
/// the consistency markers instance column remains.
pub(crate) fn build_secondary_perm_params<F: PrimeField>(
    S: &PlonkStructure<F>,
    perm_data: &crate::plonk::permutation::PermutationData,
    k_table_size: usize,
) -> PermutationParams {
    let num_io = vec![CONSISTENCY_MARKERS_COUNT];
    let num_advice = S.num_advice_columns;
    let n_rows = 1 << k_table_size;

    let sigma = flatten_permutation_to_sigma(
        perm_data,
        k_table_size,
        &num_io,
        num_advice,
    );

    let num_instances = CONSISTENCY_MARKERS_COUNT;
    let z_len_unpadded = num_instances + num_advice * n_rows;
    let k_z = z_len_unpadded.next_power_of_two().trailing_zeros() as usize;
    let k_w = (num_advice * n_rows).next_power_of_two().trailing_zeros() as usize;

    PermutationParams {
        k_z,
        k_w,
        num_instances,
        permutation: sigma,
    }
}

/// Convert PermutationData's per-cell mapping into a flat σ for the
/// permutation argument.
///
/// Returns a Vec<usize> of length Z_len_padded where Z_len_padded is the
/// next power of 2 ≥ (sum of num_io + num_advice * n_rows).
///
/// For positions outside the actual z (padded zeros), σ is the identity
/// (self-loop), so they don't impose constraints.
fn flatten_permutation_to_sigma(
    perm_data: &PermutationData,
    k_table_size: usize,
    num_io: &[usize],
    num_advice: usize,
) -> Vec<usize> {
    let num_rows = 1 << k_table_size;

    // Lengths of each "column slot" in the flat z vector, in the same order
    // as the matrix construction:
    //   instance_col_0 (num_io[0] slots), instance_col_1 (num_io[1] slots),
    //   ..., advice_col_0 (num_rows slots), advice_col_1 (num_rows slots), ...
    let rows_len: Box<[usize]> = num_io
        .iter()
        .copied()
        .chain(std::iter::repeat(num_rows).take(num_advice))
        .collect();

    let to_flat_column_offset = |column: &Column<Any>| -> usize {
        match column.column_type() {
            Any::Instance => column.index(),
            Any::Advice(_) => num_io.len() + column.index(),
            Any::Fixed => unreachable!("'fixed column' can't be a part of permutation"),
        }
    };

    let to_flat_index = |column: &Column<Any>, row: usize| -> usize {
        rows_len
            .iter()
            .take(to_flat_column_offset(column))
            .sum::<usize>()
            + row
    };

    let z_len_unpadded: usize = rows_len.iter().sum();
    let z_len_padded = z_len_unpadded.next_power_of_two();

    // Start with the identity permutation (every position maps to itself).
    let mut sigma: Vec<usize> = (0..z_len_padded).collect();

    // Walk each cell in the permutation data and set σ.
    //
    // perm_data.columns is the same ordering as perm_data.mapping's outer index.
    // mapping[col_idx][row] = (cycle_col_idx_into_columns, cycle_row)
    //   meaning: the next cell in this cycle is at perm_data.columns[cycle_col_idx_into_columns]
    //   at row cycle_row.
    for (col_idx_in_columns, column) in perm_data.columns.iter().enumerate() {
        // Skip fixed columns (they don't participate in permutation per construct_permutation_matrix).
        if matches!(column.column_type(), Any::Fixed) {
            continue;
        }

        let column_mapping = &perm_data.mapping[col_idx_in_columns];

        // For instance columns, only the first num_io[col_idx] rows are valid.
        let effective_rows = match column.column_type() {
            Any::Instance => num_io.get(column.index()).copied().unwrap_or(0),
            Any::Advice(_) => num_rows,
            Any::Fixed => unreachable!(),
        };

        for row in 0..effective_rows {
            let (next_col_idx_in_columns, next_row) = column_mapping[row];
            let next_column = &perm_data.columns[next_col_idx_in_columns];

            // Skip if the cycle points to a fixed column (shouldn't happen, but defensive).
            if matches!(next_column.column_type(), Any::Fixed) {
                continue;
            }

            let from_flat = to_flat_index(column, row);
            let to_flat = to_flat_index(next_column, next_row);

            sigma[from_flat] = to_flat;
        }
    }

    sigma
}

// =====================================================================
// Prover
// =====================================================================

#[instrument(name = "prove_secondary_gate_identity", skip_all)]
pub fn prove_secondary_gate_identity<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    trace: &RelaxedPlonkTrace<C, CONSISTENCY_MARKERS_COUNT>,
    S: &PlonkStructure<C::ScalarExt>,
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> SecondaryGateProof<C>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    prove_secondary_gate_identity_raw(
        params,
        &trace.W.W[0],
        &trace.W.E,
        &trace.U.challenges,
        trace.U.u,
        &trace.U.E_commitment,
        &S.selectors,
        &S.fixed_columns,
        ipa_params,
        transcript,
    )
}

fn prove_secondary_gate_identity_raw<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    witness_flat: &[C::ScalarExt], // flat witness vector
    e_col: &[C::ScalarExt],        // unpadded
    challenges: &[C::ScalarExt],
    u_relaxed: C::ScalarExt,
    e_commitment: &C, // U.E_commitment (for absorbing into transcript)
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> SecondaryGateProof<C>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let n = 1usize << params.k;
    let num_witness = params.num_witness_cols;

    // 1. Split the witnesses into per-column slices.
    //    Assumption: witnesses is laid out as [col_0_row_0, col_0_row_1, ...,
    //                                       col_0_row_{n-1}, col_1_row_0, ...].
    //    Each column has length n. If the actual length is < num_witness * n,
    //    pad with zeros.
    let witness_columns: Vec<Vec<C::ScalarExt>> = (0..num_witness)
        .map(|col_idx| {
            let start = col_idx * n;
            let end = start + n;
            if start < witness_flat.len() {
                let raw_end = end.min(witness_flat.len());
                let mut col = witness_flat[start..raw_end].to_vec();
                col.resize(n, C::ScalarExt::ZERO);
                col
            } else {
                vec![C::ScalarExt::ZERO; n]
            }
        })
        .collect();

    let e_col = pad_to(e_col, n);

    // Convert selectors (Vec<bool>) to scalars and pad.
    let selectors_padded: Vec<Vec<C::ScalarExt>> = selectors
        .iter()
        .map(|sel| {
            sel.iter()
                .map(|&b| {
                    if b {
                        C::ScalarExt::ONE
                    } else {
                        C::ScalarExt::ZERO
                    }
                })
                .chain(std::iter::repeat(C::ScalarExt::ZERO))
                .take(n)
                .collect()
        })
        .collect();
    let fixed_padded: Vec<Vec<C::ScalarExt>> = fixed_columns.iter().map(|f| pad_to(f, n)).collect();

    // 2. Commit each witness column separately.
    //    advice_column_commits[i] uses generators ipa_params.ck[i*n..(i+1)*n].
    let advice_column_commitments: Vec<C> = witness_columns
        .iter()
        .enumerate()
        .map(|(col_idx, col)| {
            let gen_start = col_idx * n;
            let gen_end = gen_start + n;
            let gens = &ipa_params.ck[gen_start..gen_end];
            best_multiexp(col, gens).to_affine()
        })
        .collect();

    // Absorb per-column commitments into transcript.
    for c in &advice_column_commitments {
        transcript.absorb_point(c);
    }
    // Also absorb E commitment (already in U, but the verifier will use U.E_commitment).
    transcript.absorb_point(e_commitment);

    // 3. Derive sumcheck initial randomness r.
    let r: Vec<C::ScalarExt> = (0..params.k)
        .map(|_| {
            let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
            transcript.absorb_field(C::scalar_to_base(&c).unwrap());
            c
        })
        .collect();

    // 4. Run sumcheck.
    let num_selectors = selectors_padded.len();
    let num_fixed = fixed_padded.len();

    let mut polys = Vec::with_capacity(1 + num_witness + 1 + num_selectors + num_fixed);
    polys.push(eq_evals_on_hypercube(&r));
    polys.extend(witness_columns.iter().cloned());
    polys.push(e_col.clone());
    polys.extend(selectors_padded.iter().cloned());
    polys.extend(fixed_padded.iter().cloned());

    let challenges_clone = challenges;
    let u_val = u_relaxed;
    let gate_fn = params.gate_minus_e.clone();

    let combine = move |inputs: &[C::ScalarExt]| -> C::ScalarExt {
        let eq_val = inputs[0];
        let mut idx = 1;
        let w = &inputs[idx..idx + num_witness];
        idx += num_witness;
        let e = inputs[idx];
        idx += 1;
        let s = &inputs[idx..idx + num_selectors];
        idx += num_selectors;
        let f = &inputs[idx..idx + num_fixed];

        eq_val
            * gate_fn(&GateInputs {
                witness_at_point: w,
                e_at_point: e,
                challenges: &challenges_clone,
                u: u_val,
                selectors_at_point: s,
                fixed_at_point: f,
            })
    };

    let sumcheck_degree = params.gate_degree + 1;
    let (sumcheck_proof, sumcheck_output) = sumcheck_prove::<C, _>(
        &mut polys,
        sumcheck_degree,
        combine,
        C::ScalarExt::ZERO,
        params.k,
        transcript,
    );

    // 5. Extract evaluations.
    let witness_evals: Vec<C::ScalarExt> = polys[1..1 + num_witness].iter().map(|p| p[0]).collect();
    let e_eval = polys[1 + num_witness][0];

    // 6. Open via IPA. Each witness column uses its own generator slice;
    //    E uses generators [0, n).
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    let witness_openings: Vec<IpaProof<C>> = witness_columns
        .iter()
        .enumerate()
        .map(|(col_idx, col)| {
            let gen_start = col_idx * n;
            let gen_end = gen_start + n;
            let gens = &ipa_params.ck[gen_start..gen_end];
            ipa_prove_single_with_generators(gens, &ipa_params.aux, col, &b_eq, transcript)
        })
        .collect();

    let e_gens = &ipa_params.ck[..n];
    let e_opening =
        ipa_prove_single_with_generators(e_gens, &ipa_params.aux, &e_col, &b_eq, transcript);

    SecondaryGateProof {
        advice_column_commitments,
        sumcheck_proof,
        witness_evals,
        e_eval,
        witness_openings,
        e_opening,
    }
}

// =====================================================================
// Verifier
// =====================================================================

#[instrument(name = "verify_secondary_gate_identity", skip_all)]
pub fn verify_secondary_gate_identity<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    U: &RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>,
    S: &PlonkStructure<C::ScalarExt>,
    ipa_params: &IpaParams<C>,
    proof: &SecondaryGateProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    verify_secondary_gate_identity_raw(
        params,
        U,
        &S.selectors,
        &S.fixed_columns,
        ipa_params,
        proof,
        transcript,
    )
}

fn verify_secondary_gate_identity_raw<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    U: &RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>,
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    ipa_params: &IpaParams<C>,
    proof: &SecondaryGateProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let n = 1usize << params.k;
    let num_witness = params.num_witness_cols;

    // 1. Reconstruction check: per-column commits sum to U.W_commitments[0].
    if U.W_commitments.len() != 1 {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "expected 1 W_commitment in U, got {}",
                U.W_commitments.len()
            ),
        });
    }
    if proof.advice_column_commitments.len() != num_witness {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "wrong number of advice column commits: got {}, expected {}",
                proof.advice_column_commitments.len(),
                num_witness
            ),
        });
    }

    let reconstructed: C = proof
        .advice_column_commitments
        .iter()
        .fold(C::CurveExt::identity(), |acc, c| acc + c.to_curve())
        .to_affine();
    if reconstructed != U.W_commitments[0] {
        return Err(VerifyError::OpeningFailed {
            error: "advice column commits don't reconstruct U.W_commitments[0]".into(),
        });
    }

    // 2. Absorb commitments (mirror prover).
    for c in &proof.advice_column_commitments {
        transcript.absorb_point(c);
    }
    transcript.absorb_point(&U.E_commitment);

    // 3. Derive sumcheck randomness r.
    let r: Vec<C::ScalarExt> = (0..params.k)
        .map(|_| {
            let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
            transcript.absorb_field(C::scalar_to_base(&c).unwrap());
            c
        })
        .collect();

    // 4. Verify sumcheck.
    let sumcheck_degree = params.gate_degree + 1;
    let sumcheck_output = sumcheck_verify::<C>(
        &proof.sumcheck_proof,
        C::ScalarExt::ZERO,
        sumcheck_degree,
        params.k,
        transcript,
    )?;

    // 5. Evaluate eq, selectors, fixed at sumcheck challenge point.
    let eq_at_point = eq(&sumcheck_output.challenges, &r);

    let selectors_at_point: Vec<C::ScalarExt> = selectors
        .iter()
        .map(|sel| {
            let padded: Vec<C::ScalarExt> = sel
                .iter()
                .map(|&b| {
                    if b {
                        C::ScalarExt::ONE
                    } else {
                        C::ScalarExt::ZERO
                    }
                })
                .chain(std::iter::repeat(C::ScalarExt::ZERO))
                .take(n)
                .collect();
            evaluate_mle(&padded, &sumcheck_output.challenges)
        })
        .collect();
    let fixed_at_point: Vec<C::ScalarExt> = fixed_columns
        .iter()
        .map(|f| {
            let padded = pad_to(f, n);
            evaluate_mle(&padded, &sumcheck_output.challenges)
        })
        .collect();

    // 6. Check gate identity at sumcheck endpoint.
    let gate_at_point = (params.gate_minus_e)(&GateInputs {
        witness_at_point: &proof.witness_evals,
        e_at_point: proof.e_eval,
        challenges: &U.challenges,
        u: U.u,
        selectors_at_point: &selectors_at_point,
        fixed_at_point: &fixed_at_point,
    });
    let expected_combined = eq_at_point * gate_at_point;

    if expected_combined != sumcheck_output.final_eval {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "gate identity mismatch at sumcheck endpoint: expected {:?}, got {:?}",
                expected_combined, sumcheck_output.final_eval
            ),
        });
    }

    // 7. Verify per-column IPA openings.
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    for (col_idx, opening) in proof.witness_openings.iter().enumerate() {
        let gen_start = col_idx * n;
        let gen_end = gen_start + n;
        let gens = &ipa_params.ck[gen_start..gen_end];
        ipa_verify_single_with_generators(
            gens,
            &ipa_params.aux,
            proof.advice_column_commitments[col_idx],
            proof.witness_evals[col_idx],
            &b_eq,
            opening,
            transcript,
        )?;
    }

    // E uses the first n generators.
    let e_gens = &ipa_params.ck[..n];
    ipa_verify_single_with_generators(
        e_gens,
        &ipa_params.aux,
        U.E_commitment,
        proof.e_eval,
        &b_eq,
        &proof.e_opening,
        transcript,
    )?;

    Ok(())
}

fn pad_to<F: Field + Copy>(slice: &[F], n: usize) -> Vec<F> {
    let mut v = Vec::with_capacity(n);
    v.extend_from_slice(slice);
    v.resize(n, F::ZERO);
    v
}

fn per_variable_degree<F: PrimeField>(expr: &Expression<F>) -> usize {
    expr.evaluate(
        &|_| 0,           // constants: degree 0
        &|_query| 1,      // ANY polynomial (advice/selector/fixed): degree 1
        &|_| 1,           // challenges: degree 1
        &|a| a,           // negation: no change
        &|a, b| a.max(b), // sum: max
        &|a, b| a + b,    // product: sum
        &|a, _| a,        // scaled by constant: no change
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_proofs::halo2curves::bn256::{Fq, Fr, G1Affine};
    use rand::{rngs::OsRng, RngCore};
    use std::sync::Arc;

    use crate::{
        commitment::CommitmentKey,
        nifs::sangria::{
            accumulator::{RelaxedPlonkInstance, SCInstancesHashAcc},
            ipa::IpaParams,
        },
        poseidon::{PoseidonRO, ROPair},
    };

    type RO = <PoseidonRO<5, 4> as ROPair<Fq>>::OffCircuit;

    fn fresh_transcript() -> RO {
        let constants = <RO as ROTrait<Fq>>::Constants::new(10, 60);
        <RO as ROTrait<Fq>>::new(constants)
    }

    /// Build a CommitmentKey large enough to commit num_witness columns of
    /// length n each (so num_witness * n generators), with extra padding.
    fn setup_ck(
        num_witness: usize,
        n: usize,
    ) -> (Arc<CommitmentKey<G1Affine>>, IpaParams<G1Affine>) {
        let total = num_witness * n;
        let ck_k = total.next_power_of_two().trailing_zeros() as usize;
        let ck = Arc::new(CommitmentKey::<G1Affine>::setup(ck_k, b"gate-id-test"));
        let params = IpaParams::from_ck(&ck);
        (ck, params)
    }

    /// Build a satisfying RELAXED trace for the gate `q · (a · b - c) = E`.
    ///
    /// We construct a "fresh" relaxed trace (u = 1, E = 0). This corresponds
    /// to the non-relaxed case after lifting: the gate identity becomes
    /// `q · (a · b - c) = 0`, i.e., `a · b = c` wherever q = 1.
    ///
    /// Witness layout: column-major flat vector.
    /// Returns: (witness_flat, e_col, selectors, fixed_columns, num_witness, n)
    fn build_satisfying_trace_data(
        k: usize,
    ) -> (Vec<Fr>, Vec<Fr>, Vec<Vec<bool>>, Vec<Vec<Fr>>, usize, usize) {
        let n = 1 << k;
        let num_witness = 3; // a, b, c
        let mut rng = OsRng;

        // Build columns row by row.
        let mut a = Vec::with_capacity(n);
        let mut b = Vec::with_capacity(n);
        let mut c = Vec::with_capacity(n);
        let mut q = Vec::with_capacity(n);

        for i in 0..n {
            let ai = Fr::from(rng.next_u64());
            let bi = Fr::from(rng.next_u64());
            // Alternate selector pattern.
            let qi_bool = i % 2 == 0;
            let qi = if qi_bool { Fr::ONE } else { Fr::ZERO };
            let ci = if qi == Fr::ONE {
                ai * bi
            } else {
                Fr::from(rng.next_u64())
            };

            a.push(ai);
            b.push(bi);
            c.push(ci);
            q.push(qi_bool);
        }

        // Column-major flat layout: [a..., b..., c...]
        let witness_flat: Vec<Fr> = a.iter().chain(b.iter()).chain(c.iter()).copied().collect();

        let e_col = vec![Fr::ZERO; n];
        let selectors = vec![q];
        let fixed_columns: Vec<Vec<Fr>> = vec![]; // no fixed columns for this gate

        (
            witness_flat,
            e_col,
            selectors,
            fixed_columns,
            num_witness,
            n,
        )
    }

    /// Build a `RelaxedPlonkInstance` matching our witness.
    ///
    /// For tests, we manually compute the W commitment and set u = 1, E = 0.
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

    /// The gate `q · (a · b - c) - E`.
    fn gate_evaluator() -> Arc<dyn Fn(&GateInputs<'_, Fr>) -> Fr + Send + Sync> {
        Arc::new(|inputs: &GateInputs<'_, Fr>| -> Fr {
            let a = inputs.witness_at_point[0];
            let b = inputs.witness_at_point[1];
            let c = inputs.witness_at_point[2];
            let q = inputs.selectors_at_point[0];

            // For u = 1 (fresh relaxed): q · (a · b - c) - E
            q * (a * b - c) - inputs.e_at_point
        })
    }

    #[test]
    fn gate_identity_roundtrip() {
        let k = 4; // small for fast tests
        let (witness_flat, e_col, selectors_bool, fixed_columns, num_witness, n) =
            build_satisfying_trace_data(k);
        let (ck, ipa_params) = setup_ck(num_witness, n);

        // Convert bool selectors to Fr.
        let selectors_f: Vec<Vec<bool>> = selectors_bool
            .iter()
            .map(|s| s.iter().map(|&b| if b { true } else { false }).collect())
            .collect();

        let U = build_relaxed_instance(&witness_flat, &e_col, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            // Gate is q·a·b - q·c. Max per-variable degree = 3 (q, a, b all appear).
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        // Prove. We call the `_raw` variant directly to avoid needing a full
        // PlonkStructure — the wrapper that takes one is only useful in
        // production integration.
        let mut prover_t = fresh_transcript();
        let proof = prove_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &witness_flat,
            &e_col,
            &U.challenges,
            U.u,
            &U.E_commitment,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &mut prover_t,
        );

        // Verify.
        let mut verifier_t = fresh_transcript();
        let result = verify_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &U,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &proof,
            &mut verifier_t,
        );

        assert!(
            result.is_ok(),
            "honest gate identity proof should verify: {:?}",
            result
        );
    }

    #[test]
    fn gate_identity_rejects_tampered_witness_eval() {
        let k = 4;
        let (witness_flat, e_col, selectors_bool, fixed_columns, num_witness, n) =
            build_satisfying_trace_data(k);
        let (ck, ipa_params) = setup_ck(num_witness, n);

        let selectors_f: Vec<Vec<bool>> = selectors_bool
            .iter()
            .map(|s| s.iter().map(|&b| if b { true } else { false }).collect())
            .collect();

        let U = build_relaxed_instance(&witness_flat, &e_col, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        let mut proof = prove_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &witness_flat,
            &e_col,
            &U.challenges,
            U.u,
            &U.E_commitment,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &mut prover_t,
        );

        // Tamper: change one of the claimed witness evaluations.
        proof.witness_evals[0] += Fr::ONE;

        let mut verifier_t = fresh_transcript();
        let result = verify_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &U,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &proof,
            &mut verifier_t,
        );

        assert!(result.is_err(), "tampered witness eval should be rejected");
    }

    #[test]
    fn gate_identity_rejects_tampered_e_eval() {
        let k = 4;
        let (witness_flat, e_col, selectors_bool, fixed_columns, num_witness, n) =
            build_satisfying_trace_data(k);
        let (ck, ipa_params) = setup_ck(num_witness, n);

        let selectors_f: Vec<Vec<bool>> = selectors_bool
            .iter()
            .map(|s| s.iter().map(|&b| if b { true } else { false }).collect())
            .collect();

        let U = build_relaxed_instance(&witness_flat, &e_col, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        let mut proof = prove_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &witness_flat,
            &e_col,
            &U.challenges,
            U.u,
            &U.E_commitment,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &mut prover_t,
        );

        proof.e_eval += Fr::ONE;

        let mut verifier_t = fresh_transcript();
        let result = verify_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &U,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &proof,
            &mut verifier_t,
        );

        assert!(result.is_err(), "tampered E eval should be rejected");
    }

    #[test]
    fn gate_identity_rejects_tampered_advice_commitment() {
        let k = 4;
        let (witness_flat, e_col, selectors_bool, fixed_columns, num_witness, n) =
            build_satisfying_trace_data(k);
        let (ck, ipa_params) = setup_ck(num_witness, n);

        let selectors_f: Vec<Vec<bool>> = selectors_bool
            .iter()
            .map(|s| s.iter().map(|&b| if b { true } else { false }).collect())
            .collect();

        let U = build_relaxed_instance(&witness_flat, &e_col, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        let mut proof = prove_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &witness_flat,
            &e_col,
            &U.challenges,
            U.u,
            &U.E_commitment,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &mut prover_t,
        );

        // Swap two advice column commitments. The reconstruction check should fail.
        // (Actually: their sum is unchanged, so reconstruction passes. But the IPA
        // openings will fail because each opening is bound to a specific generator slice.)
        proof.advice_column_commitments.swap(0, 1);
        // Also swap the openings to be consistent within the proof, otherwise
        // the swap is too obviously broken at the opening stage.
        proof.witness_openings.swap(0, 1);
        proof.witness_evals.swap(0, 1);

        let mut verifier_t = fresh_transcript();
        let result = verify_secondary_gate_identity_raw::<G1Affine>(
            &params,
            &U,
            &selectors_f,
            &fixed_columns,
            &ipa_params,
            &proof,
            &mut verifier_t,
        );

        // The swap means column 0's data is committed against column 1's
        // generators (and vice versa). The IPA openings won't verify against
        // the swapped commitments.
        assert!(
            result.is_err(),
            "swapping commitments should break IPA verification"
        );
    }

    #[test]
    fn gate_identity_rejects_bad_witness() {
        let k = 4;
        let (mut witness_flat, e_col, selectors_bool, fixed_columns, num_witness, n) =
            build_satisfying_trace_data(k);

        // Tamper with the witness BEFORE committing. The gate identity is violated
        // at some row.
        witness_flat[0] += Fr::ONE; // change a[0]

        let (ck, ipa_params) = setup_ck(num_witness, n);

        let selectors_f: Vec<Vec<bool>> = selectors_bool
            .iter()
            .map(|s| s.iter().map(|&b| if b { true } else { false }).collect())
            .collect();

        let U = build_relaxed_instance(&witness_flat, &e_col, &ck);

        let params = GateIdentityParams::<Fr> {
            k,
            gate_degree: 3,
            num_witness_cols: num_witness,
            gate_minus_e: gate_evaluator(),
        };

        let mut prover_t = fresh_transcript();
        // The prover's sumcheck has a `debug_assert` that catches inconsistent
        // partial sums. Wrap in catch_unwind so both debug and release work.
        let prove_result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            prove_secondary_gate_identity_raw::<G1Affine>(
                &params,
                &witness_flat,
                &e_col,
                &U.challenges,
                U.u,
                &U.E_commitment,
                &selectors_f,
                &fixed_columns,
                &ipa_params,
                &mut prover_t,
            )
        }));

        match prove_result {
            Ok(proof) => {
                // Release mode: prover returns. Verifier should reject.
                let mut verifier_t = fresh_transcript();
                let result = verify_secondary_gate_identity_raw::<G1Affine>(
                    &params,
                    &U,
                    &selectors_f,
                    &fixed_columns,
                    &ipa_params,
                    &proof,
                    &mut verifier_t,
                );
                assert!(
                    result.is_err(),
                    "bad witness should be rejected by verifier"
                );
            }
            Err(_) => {
                // Debug mode: prover panicked on consistency check. Also acceptable.
            }
        }
    }
}
