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
        sumcheck::{SumcheckOutput, SumcheckProof, sumcheck_prove, sumcheck_verify},
    },
    nifs::sangria::{
        CONSISTENCY_MARKERS_COUNT, VerifyError, accumulator::{RelaxedPlonkInstance, RelaxedPlonkTrace}, batched_ipa::{ChunkIpaSlot, ChunkIpaVerifyInput}, ipa::{
            IpaParams, IpaProof, ipa_prove_single_with_generators, ipa_verify_single_deferred, ipa_verify_single_with_generators
        }, secondary_decider::{
            PermutationParams, eval_expr::CompiledGate, msm_accumulator::MsmAccumulator
        }
    },
    plonk::{PlonkStructure, permutation::PermutationData},
    polynomial::{Expression, expression::QueryIndexContext},
    poseidon::ROTrait,
    util::ScalarToBase,
};

// =====================================================================
// Proof structure
// =====================================================================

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

// =====================================================================
// Parameters
// =====================================================================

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
/// Walks the homogenized gate expression, compiles it to bytecode, and
/// wraps in a closure subtracting the E column.
///
/// Assumption: all queries have rotation 0; no lookups.
pub fn build_gate_identity_params<F: PrimeField + Send + Sync>(
    S: &PlonkStructure<F>,
    k: usize,
) -> GateIdentityParams<F> {
    let num_witness_cols = S.num_advice_columns;
    let ctx = QueryIndexContext::from(S);

    let gate_expr = S.custom_gates_lookup_compressed.homogeneous();
    let gate_degree = per_variable_degree(&gate_expr);

    let compiled = Arc::new(CompiledGate::compile(
        &gate_expr,
        ctx.num_selectors,
        ctx.num_fixed,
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
    perm_data: &PermutationData,
    k_table_size: usize,
) -> PermutationParams {
    let num_io = vec![CONSISTENCY_MARKERS_COUNT];
    let num_advice = S.num_advice_columns;
    let n_rows = 1 << k_table_size;

    let sigma = flatten_permutation_to_sigma(perm_data, k_table_size, &num_io, num_advice);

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

fn flatten_permutation_to_sigma(
    perm_data: &PermutationData,
    k_table_size: usize,
    num_io: &[usize],
    num_advice: usize,
) -> Vec<usize> {
    let num_rows = 1 << k_table_size;

    let rows_len: Box<[usize]> = num_io
        .iter()
        .copied()
        .chain(std::iter::repeat(num_rows).take(num_advice))
        .collect();

    let to_flat_column_offset = |column: &Column<Any>| -> usize {
        match column.column_type() {
            Any::Instance => column.index(),
            Any::Advice(_) => num_io.len() + column.index(),
            Any::Fixed => unreachable!("'fixed column' can't be part of permutation"),
        }
    };

    let to_flat_index = |column: &Column<Any>, row: usize| -> usize {
        rows_len.iter().take(to_flat_column_offset(column)).sum::<usize>() + row
    };

    let z_len_unpadded: usize = rows_len.iter().sum();
    let z_len_padded = z_len_unpadded.next_power_of_two();

    let mut sigma: Vec<usize> = (0..z_len_padded).collect();

    for (col_idx, column) in perm_data.columns.iter().enumerate() {
        if matches!(column.column_type(), Any::Fixed) {
            continue;
        }

        let column_mapping = &perm_data.mapping[col_idx];
        let effective_rows = match column.column_type() {
            Any::Instance => num_io.get(column.index()).copied().unwrap_or(0),
            Any::Advice(_) => num_rows,
            Any::Fixed => unreachable!(),
        };

        for row in 0..effective_rows {
            let (next_col_idx, next_row) = column_mapping[row];
            let next_column = &perm_data.columns[next_col_idx];

            if matches!(next_column.column_type(), Any::Fixed) {
                continue;
            }

            sigma[to_flat_index(column, row)] = to_flat_index(next_column, next_row);
        }
    }

    sigma
}

// =====================================================================
// Shared building blocks
// =====================================================================

/// Squeeze k scalar challenges from the transcript, absorbing each back in.
pub(crate) fn squeeze_challenge_vector<C: CurveAffine>(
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

/// Pad selectors (bool) to length n, converting to scalars.
pub(crate) fn pad_selectors<F: PrimeField>(selectors: &[Vec<bool>], n: usize) -> Vec<Vec<F>> {
    selectors
        .iter()
        .map(|sel| {
            sel.iter()
                .map(|&b| if b { F::ONE } else { F::ZERO })
                .chain(std::iter::repeat(F::ZERO))
                .take(n)
                .collect()
        })
        .collect()
}

pub(crate) fn pad_to<F: Field + Copy>(slice: &[F], n: usize) -> Vec<F> {
    let mut v = Vec::with_capacity(n);
    v.extend_from_slice(slice);
    v.resize(n, F::ZERO);
    v
}

fn per_variable_degree<F: PrimeField>(expr: &Expression<F>) -> usize {
    expr.evaluate(
        &|_| 0,
        &|_query| 1,
        &|_| 1,
        &|a| a,
        &|a, b| a.max(b),
        &|a, b| a + b,
        &|a, _| a,
    )
}

/// Split a flat witness vector into per-column slices of length n.
///
/// Assumes column-major layout: `witness_flat[col_idx * n + row]`.
/// Missing entries are padded with zeros.
pub(crate) fn split_witness_columns<F: PrimeField>(
    witness_flat: &[F],
    num_witness: usize,
    n: usize,
) -> Vec<Vec<F>> {
    (0..num_witness)
        .map(|col_idx| {
            let start = col_idx * n;
            let end = start + n;
            if start < witness_flat.len() {
                let raw_end = end.min(witness_flat.len());
                let mut col = witness_flat[start..raw_end].to_vec();
                col.resize(n, F::ZERO);
                col
            } else {
                vec![F::ZERO; n]
            }
        })
        .collect()
}

/// Commit each witness column under its disjoint generator slice
/// ck[i*n .. (i+1)*n].
fn commit_advice_columns<C: CurveAffine>(
    witness_columns: &[Vec<C::ScalarExt>],
    n: usize,
    ipa_params: &IpaParams<C>,
) -> Vec<C> {
    witness_columns
        .iter()
        .enumerate()
        .map(|(col_idx, col)| {
            let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
            best_multiexp(col, gens).to_affine()
        })
        .collect()
}

/// Reconstruction check: sum of advice column commits should equal U.W_commitments[0].
fn check_reconstruction<C: CurveAffine>(
    advice_commits: &[C],
    expected: &C,
    num_witness: usize,
) -> Result<(), VerifyError> {
    if advice_commits.len() != num_witness {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "wrong number of advice column commits: got {}, expected {}",
                advice_commits.len(),
                num_witness
            ),
        });
    }

    let reconstructed: C = advice_commits
        .iter()
        .fold(C::CurveExt::identity(), |acc, c| acc + c.to_curve())
        .to_affine();

    if reconstructed != *expected {
        return Err(VerifyError::OpeningFailed {
            error: "advice column commits don't reconstruct U.W_commitments[0]".into(),
        });
    }
    Ok(())
}

/// Build the sumcheck `polys` vector in canonical order:
///   [eq(*, r), witness columns..., E, selectors..., fixed columns...]
fn build_sumcheck_polys<F: PrimeField>(
    r: &[F],
    witness_columns: &[Vec<F>],
    e_col: &[F],
    selectors_padded: &[Vec<F>],
    fixed_padded: &[Vec<F>],
) -> Vec<Vec<F>> {
    let mut polys = Vec::with_capacity(1 + witness_columns.len() + 1 + selectors_padded.len() + fixed_padded.len());
    polys.push(eq_evals_on_hypercube(r));
    polys.extend(witness_columns.iter().cloned());
    polys.push(e_col.to_vec());
    polys.extend(selectors_padded.iter().cloned());
    polys.extend(fixed_padded.iter().cloned());
    polys
}

/// Build the closure passed to sumcheck that combines per-poly values
/// into `eq · gate_minus_e(...)`.
///
/// Returned closure is `move`-captured by the sumcheck call.
fn make_sumcheck_combine<F: PrimeField + Send + Sync>(
    gate_fn: Arc<dyn Fn(&GateInputs<'_, F>) -> F + Send + Sync>,
    challenges: Vec<F>,
    u: F,
    num_witness: usize,
    num_selectors: usize,
    num_fixed: usize,
) -> impl Fn(&[F]) -> F + Send + Sync {
    move |inputs: &[F]| -> F {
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
                challenges: &challenges,
                u,
                selectors_at_point: s,
                fixed_at_point: f,
            })
    }
}

// =====================================================================
// Verifier prelude (shared by immediate + deferred)
// =====================================================================

/// Output of the verifier prelude: data needed for the final IPA verifications.
struct VerifierContext<F: PrimeField> {
    /// Sumcheck result, including its challenges (= MLE evaluation point).
    sumcheck_output: SumcheckOutput<F>,
    /// b vector for the IPA openings: eq_evals at sumcheck's challenges.
    b_eq: Vec<F>,
}

/// Run reconstruction check, transcript replay, sumcheck verification,
/// and the sumcheck endpoint check.
///
/// Returns the sumcheck output and b_eq, both needed by the IPA verifier.
fn verifier_prelude<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    U: &RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>,
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    proof: &SecondaryGateProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<VerifierContext<C::ScalarExt>, VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let n = 1usize << params.k;
    let num_witness = params.num_witness_cols;

    // 1. Reconstruction check.
    if U.W_commitments.len() != 1 {
        return Err(VerifyError::OpeningFailed {
            error: format!("expected 1 W_commitment, got {}", U.W_commitments.len()),
        });
    }
    check_reconstruction(&proof.advice_column_commitments, &U.W_commitments[0], num_witness)?;

    // 2. Transcript replay.
    for c in &proof.advice_column_commitments {
        transcript.absorb_point(c);
    }
    transcript.absorb_point(&U.E_commitment);

    let r: Vec<C::ScalarExt> = squeeze_challenge_vector::<C>(transcript, params.k);

    // 3. Sumcheck verification.
    let sumcheck_degree = params.gate_degree + 1;
    let sumcheck_output = sumcheck_verify::<C>(
        &proof.sumcheck_proof,
        C::ScalarExt::ZERO,
        sumcheck_degree,
        params.k,
        transcript,
    )?;

    // 4. Sumcheck endpoint check.
    let eq_at_point = eq(&sumcheck_output.challenges, &r);

    let selectors_padded = pad_selectors::<C::ScalarExt>(selectors, n);
    let selectors_at_point: Vec<C::ScalarExt> = selectors_padded
        .iter()
        .map(|sel| evaluate_mle(sel, &sumcheck_output.challenges))
        .collect();
    let fixed_at_point: Vec<C::ScalarExt> = fixed_columns
        .iter()
        .map(|f| evaluate_mle(&pad_to(f, n), &sumcheck_output.challenges))
        .collect();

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

    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    Ok(VerifierContext { sumcheck_output, b_eq })
}

// =====================================================================
// Prover
// =====================================================================

/// Per-chunk gate identity proof data, WITHOUT IPA openings.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct GatePartialProof<C: CurveAffine> {
    pub advice_column_commitments: Vec<C>,
    pub sumcheck_proof: SumcheckProof<C::ScalarExt>,
    pub witness_evals: Vec<C::ScalarExt>,
    pub e_eval: C::ScalarExt,
}

/// IPA inputs for one chunk's gate identity, one per advice column + one for E.
#[derive(Clone, Debug)]
pub struct GateIpaSlotData<C: CurveAffine> {
    /// IPA slot data per advice column, in column order.
    pub columns: Vec<ChunkIpaSlot<C>>,
    /// IPA slot data for the E column.
    pub e: ChunkIpaSlot<C>,
}

/// Partial prover: runs everything except the IPA openings, returning
/// IPA slot data for external use.
#[instrument(name = "prove_secondary_gate_identity_partial", skip_all)]
pub fn prove_secondary_gate_identity_partial<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    trace: &RelaxedPlonkTrace<C, CONSISTENCY_MARKERS_COUNT>,
    S: &PlonkStructure<C::ScalarExt>,
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> (GatePartialProof<C>, GateIpaSlotData<C>)
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    prove_secondary_gate_identity_partial_raw(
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

fn prove_secondary_gate_identity_partial_raw<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    witness_flat: &[C::ScalarExt],
    e_col: &[C::ScalarExt],
    challenges: &[C::ScalarExt],
    u_relaxed: C::ScalarExt,
    e_commitment: &C,
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> (GatePartialProof<C>, GateIpaSlotData<C>)
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let n = 1usize << params.k;
    let num_witness = params.num_witness_cols;

    // ----------------------------------------------------------------
    // Phase 1: Prepare witness, E, selectors, fixed (all padded to n).
    // ----------------------------------------------------------------
    let witness_columns = split_witness_columns::<C::ScalarExt>(witness_flat, num_witness, n);
    let e_col = pad_to(e_col, n);
    let selectors_padded = pad_selectors::<C::ScalarExt>(selectors, n);
    let fixed_padded: Vec<Vec<C::ScalarExt>> = fixed_columns.iter().map(|f| pad_to(f, n)).collect();

    // ----------------------------------------------------------------
    // Phase 2: Commit advice columns, absorb commitments.
    // ----------------------------------------------------------------
    let advice_column_commitments = commit_advice_columns(&witness_columns, n, ipa_params);

    for c in &advice_column_commitments {
        transcript.absorb_point(c);
    }
    transcript.absorb_point(e_commitment);

    // ----------------------------------------------------------------
    // Phase 3: Sumcheck.
    // ----------------------------------------------------------------
    let r = squeeze_challenge_vector::<C>(transcript, params.k);

    let mut polys = build_sumcheck_polys(&r, &witness_columns, &e_col, &selectors_padded, &fixed_padded);

    let combine = make_sumcheck_combine(
        params.gate_minus_e.clone(),
        challenges.to_vec(),
        u_relaxed,
        num_witness,
        selectors_padded.len(),
        fixed_padded.len(),
    );

    let sumcheck_degree = params.gate_degree + 1;
    let (sumcheck_proof, sumcheck_output) = sumcheck_prove::<C, _>(
        &mut polys,
        sumcheck_degree,
        combine,
        C::ScalarExt::ZERO,
        params.k,
        transcript,
    );

    // ----------------------------------------------------------------
    // Phase 4: Extract claimed evaluations.
    // ----------------------------------------------------------------
    let witness_evals: Vec<C::ScalarExt> =
        polys[1..1 + num_witness].iter().map(|p| p[0]).collect();
    let e_eval = polys[1 + num_witness][0];

    // ----------------------------------------------------------------
    // Phase 5: Build IPA slot data.
    // ----------------------------------------------------------------
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    let columns: Vec<ChunkIpaSlot<C>> = witness_columns.into_iter().enumerate().map(|(col_idx, col)| {
        ChunkIpaSlot {
            f: col,
            b: b_eq.clone(),
            commit: advice_column_commitments[col_idx],
            value: witness_evals[col_idx],
        }
    }).collect();

    let e_slot = ChunkIpaSlot {
        f: e_col,
        b: b_eq,
        commit: *e_commitment,
        value: e_eval,
    };

    let partial = GatePartialProof {
        advice_column_commitments,
        sumcheck_proof,
        witness_evals,
        e_eval,
    };

    let ipa_data = GateIpaSlotData {
        columns,
        e: e_slot,
    };

    (partial, ipa_data)
}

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
    witness_flat: &[C::ScalarExt],
    e_col: &[C::ScalarExt],
    challenges: &[C::ScalarExt],
    u_relaxed: C::ScalarExt,
    e_commitment: &C,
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

    let (partial, ipa_data) = prove_secondary_gate_identity_partial_raw(
        params,
        witness_flat, e_col, challenges, u_relaxed, e_commitment,
        selectors, fixed_columns, ipa_params, transcript,
    );

    // Run all advice column IPAs.
    let witness_openings: Vec<IpaProof<C>> = ipa_data.columns.iter().enumerate().map(|(col_idx, slot)| {
        let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
        ipa_prove_single_with_generators(gens, &ipa_params.aux, &slot.f, &slot.b, transcript)
    }).collect();

    // Run E IPA.
    let e_opening = ipa_prove_single_with_generators(
        &ipa_params.ck[..n],
        &ipa_params.aux,
        &ipa_data.e.f,
        &ipa_data.e.b,
        transcript,
    );

    SecondaryGateProof {
        advice_column_commitments: partial.advice_column_commitments,
        sumcheck_proof: partial.sumcheck_proof,
        witness_evals: partial.witness_evals,
        e_eval: partial.e_eval,
        witness_openings,
        e_opening,
    }
}

// =====================================================================
// Verifier: immediate
// =====================================================================

/// Verifier IPA inputs for one chunk's gate identity.
#[derive(Clone, Debug)]
pub struct GateIpaVerifyData<C: CurveAffine> {
    pub columns: Vec<ChunkIpaVerifyInput<C>>,
    pub e: ChunkIpaVerifyInput<C>,
}

/// Partial verifier: runs reconstruction, transcript replay, sumcheck verify,
/// and endpoint check. Returns IPA verify inputs for external use.
#[instrument(name = "verify_secondary_gate_identity_partial", skip_all)]
pub fn verify_secondary_gate_identity_partial<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    U: &RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>,
    S: &PlonkStructure<C::ScalarExt>,
    partial: &GatePartialProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<GateIpaVerifyData<C>, VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    verify_secondary_gate_identity_partial_raw(
        params,
        U,
        &S.selectors,
        &S.fixed_columns,
        partial,
        transcript,
    )
}

fn verify_secondary_gate_identity_partial_raw<C: CurveAffine>(
    params: &GateIdentityParams<C::ScalarExt>,
    U: &RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>,
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    partial: &GatePartialProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<GateIpaVerifyData<C>, VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let n = 1usize << params.k;
    let num_witness = params.num_witness_cols;

    // Reconstruction check + structural validation.
    if U.W_commitments.len() != 1 {
        return Err(VerifyError::OpeningFailed {
            error: format!("expected 1 W_commitment, got {}", U.W_commitments.len()),
        });
    }
    check_reconstruction(&partial.advice_column_commitments, &U.W_commitments[0], num_witness)?;

    // Transcript replay.
    for c in &partial.advice_column_commitments {
        transcript.absorb_point(c);
    }
    transcript.absorb_point(&U.E_commitment);

    let r = squeeze_challenge_vector::<C>(transcript, params.k);

    // Sumcheck verification.
    let sumcheck_degree = params.gate_degree + 1;
    let sumcheck_output = sumcheck_verify::<C>(
        &partial.sumcheck_proof,
        C::ScalarExt::ZERO,
        sumcheck_degree,
        params.k,
        transcript,
    )?;

    // Sumcheck endpoint check.
    let eq_at_point = eq(&sumcheck_output.challenges, &r);

    let selectors_padded = pad_selectors::<C::ScalarExt>(selectors, n);
    let selectors_at_point: Vec<C::ScalarExt> = selectors_padded
        .iter()
        .map(|sel| evaluate_mle(sel, &sumcheck_output.challenges))
        .collect();
    let fixed_at_point: Vec<C::ScalarExt> = fixed_columns
        .iter()
        .map(|f| evaluate_mle(&pad_to(f, n), &sumcheck_output.challenges))
        .collect();

    let gate_at_point = (params.gate_minus_e)(&GateInputs {
        witness_at_point: &partial.witness_evals,
        e_at_point: partial.e_eval,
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

    // Build IPA verify inputs.
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);

    let columns: Vec<ChunkIpaVerifyInput<C>> = partial.witness_evals.iter().enumerate().map(|(col_idx, &value)| {
        ChunkIpaVerifyInput {
            b: b_eq.clone(),
            commit: partial.advice_column_commitments[col_idx],
            value,
        }
    }).collect();

    let e = ChunkIpaVerifyInput {
        b: b_eq,
        commit: U.E_commitment,
        value: partial.e_eval,
    };

    Ok(GateIpaVerifyData { columns, e })
}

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

    let partial = GatePartialProof {
        advice_column_commitments: proof.advice_column_commitments.clone(),
        sumcheck_proof: proof.sumcheck_proof.clone(),
        witness_evals: proof.witness_evals.clone(),
        e_eval: proof.e_eval,
    };

    let verify_data = verify_secondary_gate_identity_partial_raw(
        params, U, selectors, fixed_columns, &partial, transcript,
    )?;

    // Verify per-column IPAs.
    for (col_idx, (slot, opening)) in verify_data.columns.iter().zip(proof.witness_openings.iter()).enumerate() {
        let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
        ipa_verify_single_with_generators(
            gens,
            &ipa_params.aux,
            slot.commit,
            slot.value,
            &slot.b,
            opening,
            transcript,
        )?;
    }

     // Verify E IPA.
    ipa_verify_single_with_generators(
        &ipa_params.ck[..n],
        &ipa_params.aux,
        verify_data.e.commit,
        verify_data.e.value,
        &verify_data.e.b,
        &proof.e_opening,
        transcript,
    )?;

    Ok(())
}

// =====================================================================
// Verifier: deferred (for batched MSM via MsmAccumulator)
// =====================================================================

#[instrument(name = "verify_secondary_gate_identity_deferred", skip_all)]
pub fn verify_secondary_gate_identity_deferred<C: CurveAffine, RO: ROTrait<C::Base>>(
    params: &GateIdentityParams<C::ScalarExt>,
    U: &RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>,
    S: &PlonkStructure<C::ScalarExt>,
    ipa_params: &IpaParams<C>,
    proof: &SecondaryGateProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
    accumulator: &mut MsmAccumulator<C, RO>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    verify_secondary_gate_identity_raw_deferred(
        params,
        U,
        &S.selectors,
        &S.fixed_columns,
        ipa_params,
        proof,
        transcript,
        accumulator,
    )
}

fn verify_secondary_gate_identity_raw_deferred<C: CurveAffine, RO: ROTrait<C::Base>>(
    params: &GateIdentityParams<C::ScalarExt>,
    U: &RelaxedPlonkInstance<C, CONSISTENCY_MARKERS_COUNT>,
    selectors: &[Vec<bool>],
    fixed_columns: &[Vec<C::ScalarExt>],
    ipa_params: &IpaParams<C>,
    proof: &SecondaryGateProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
    accumulator: &mut MsmAccumulator<C, RO>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let n = 1usize << params.k;

    let partial = GatePartialProof {
        advice_column_commitments: proof.advice_column_commitments.clone(),
        sumcheck_proof: proof.sumcheck_proof.clone(),
        witness_evals: proof.witness_evals.clone(),
        e_eval: proof.e_eval,
    };

    let verify_data = verify_secondary_gate_identity_partial_raw(
        params, U, selectors, fixed_columns, &partial, transcript,
    )?;

    // Deferred per-column IPAs.
    for (col_idx, (slot, opening)) in verify_data.columns.iter().zip(proof.witness_openings.iter()).enumerate() {
        let gen_start = col_idx * n;
        let gens = &ipa_params.ck[gen_start..gen_start + n];

        let deferred = ipa_verify_single_deferred(
            gens,
            gen_start,
            &ipa_params.aux,
            slot.commit,
            slot.value,
            &slot.b,
            opening,
            transcript,
        )?;
        accumulator.add(deferred)?;
    }

    // Deferred E IPA.
    let e_deferred = ipa_verify_single_deferred(
        &ipa_params.ck[..n],
        0,
        &ipa_params.aux,
        verify_data.e.commit,
        verify_data.e.value,
        &verify_data.e.b,
        &proof.e_opening,
        transcript,
    )?;
    accumulator.add(e_deferred)?;

    Ok(())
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
