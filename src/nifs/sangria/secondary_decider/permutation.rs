//! Permutation argument for the secondary's relaxed accumulator.
//!
//! Proves z[i] = z[σ(i)] for all i ∈ [0, Z_len), where:
//!   z = [instances | witness]   (concatenated, padded to power of 2)
//!   σ = the public permutation defined by the circuit's copy constraints
//!
//! Method:
//!   1. Sumcheck on Σ_x eq(x, ρ) · (z(x) - z_perm(x)) = 0
//!      where z_perm is the MLE of [z[σ(0)], z[σ(1)], ..., z[σ(N-1)]].
//!   2. Triple-batched IPA on z_commit combining three openings:
//!      z(r), z_perm(r), and the witness MLE at α (lifted into z space).
//!   3. Single IPA opening of U.W_commitments[0] at α, providing the
//!      cross-consistency check via shared witness_at_cross value.

use halo2_proofs::{
    arithmetic::{best_multiexp, CurveAffine},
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
        sumcheck::{SumcheckOutput, SumcheckProof, sumcheck_prove, sumcheck_verify},
    },
    nifs::sangria::{
        VerifyError, batched_ipa::{ChunkIpaSlot, ChunkIpaVerifyInput}, ipa::{
            IpaParams, IpaProof, ipa_prove_single_with_generators, ipa_verify_single_deferred, ipa_verify_single_with_generators
        }, secondary_decider::msm_accumulator::MsmAccumulator
    },
    poseidon::ROTrait,
    util::ScalarToBase,
};

// =====================================================================
// Proof structure
// =====================================================================

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "
    C: Serialize,
    C::ScalarExt: Serialize,
"),
    bound(deserialize = "
    C: Deserialize<'de>,
    C::ScalarExt: Deserialize<'de>,
")
)]
pub struct SecondaryPermutationProof<C: CurveAffine> {
    pub z_witness_shifted_commit: C,
    pub sumcheck_proof: SumcheckProof<C::ScalarExt>,
    pub z_at_r: C::ScalarExt,
    pub z_perm_at_r: C::ScalarExt,
    pub witness_at_cross: C::ScalarExt,

    /// Batched IPA on z_commit proving all three: z@r, z@r_perm, witness_at_cross.
    pub z_triple_batched_opening: IpaProof<C>,

    /// Standalone IPA proving witness_at_cross against U.W_commitments[0].
    pub cross_opening_W: IpaProof<C>,
}

// =====================================================================
// Parameters
// =====================================================================

#[derive(Clone, Debug)]
pub struct PermutationParams {
    pub k_z: usize,
    pub k_w: usize,
    pub num_instances: usize,
    /// σ[i] = j means z[i] should equal z[j].
    pub permutation: Vec<usize>,
}

// =====================================================================
// Shared building blocks
// =====================================================================

/// Build the inverse permutation: σ⁻¹[σ[i]] = i.
fn build_sigma_inv(permutation: &[usize]) -> Vec<usize> {
    let n = permutation.len();
    let mut sigma_inv = vec![0usize; n];
    for (i, &si) in permutation.iter().enumerate() {
        sigma_inv[si] = i;
    }
    sigma_inv
}

/// Build b_perm[j] = b_eq[σ⁻¹[j]], used to evaluate the permuted MLE.
fn build_b_perm<F: PrimeField>(b_eq: &[F], sigma_inv: &[usize]) -> Vec<F> {
    let n = b_eq.len();
    (0..n).map(|j| b_eq[sigma_inv[j]]).collect()
}

/// Build b_shifted_cross: pad b_cross with zeros so it sits at positions
/// [num_instances, num_instances + n_w) in a length-z_len vector.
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

/// Build the triple-batched b vector: b_eq + γ · b_perm + γ² · b_shifted_cross.
fn build_b_triple<F: PrimeField>(b_eq: &[F], b_perm: &[F], b_shifted_cross: &[F], gamma: F) -> Vec<F> {
    let gamma_sq = gamma * gamma;
    b_eq.iter()
        .zip(b_perm.iter())
        .zip(b_shifted_cross.iter())
        .map(|((eq, perm), sc)| *eq + gamma * *perm + gamma_sq * *sc)
        .collect()
}

/// Reconstruct z_commit = instance_commit + z_witness_shifted_commit.
///
/// instance_commit = Σ instances[i] · ck[i].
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

/// Squeeze k_z scalar challenges from the transcript, absorbing each back in.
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

/// Squeeze a single scalar challenge from the transcript, absorbing back.
fn squeeze_single<C: CurveAffine>(
    transcript: &mut impl ROTrait<C::Base>,
) -> C::ScalarExt
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let c: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
    transcript.absorb_field(C::scalar_to_base(&c).unwrap());
    c
}

// =====================================================================
// Verifier: shared logic (no IPA verification yet)
// =====================================================================

/// Output of the shared verifier prelude: all data needed to run the IPA
/// verifications (whether deferred or immediate).
struct VerifierContext<C: CurveAffine> {
    z_commit: C,
    v_triple: C::ScalarExt,
    b_triple: Vec<C::ScalarExt>,
    b_cross: Vec<C::ScalarExt>,
}

/// Run the verifier's prelude: transcript replay, sumcheck verification,
/// endpoint check. Returns the IPA inputs needed for the final openings.
///
/// Does NOT verify any IPAs — that's the caller's responsibility.
fn verifier_prelude<C: CurveAffine>(
    params: &PermutationParams,
    instances: &[C::ScalarExt],
    U_W_commitment: &C,
    ipa_params: &IpaParams<C>,
    proof: &SecondaryPermutationProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<VerifierContext<C>, VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let z_len = 1usize << params.k_z;

    if params.permutation.len() != z_len {
        return Err(VerifyError::OpeningFailed {
            error: "permutation length mismatch".into(),
        });
    }

    // Absorb commitments.
    transcript.absorb_point(U_W_commitment);
    transcript.absorb_point(&proof.z_witness_shifted_commit);

    // Derive ρ.
    let _rho: Vec<C::ScalarExt> = squeeze_challenge_vector::<C>(transcript, params.k_z);

    // Sumcheck verification.
    let sumcheck_output = sumcheck_verify::<C>(
        &proof.sumcheck_proof,
        C::ScalarExt::ZERO,
        2,
        params.k_z,
        transcript,
    )?;

    // Sumcheck endpoint check: eq(r, ρ) · (z(r) - z_perm(r)) = final_eval.
    let eq_at_r = eq(&sumcheck_output.challenges, &_rho);
    let expected = eq_at_r * (proof.z_at_r - proof.z_perm_at_r);
    if expected != sumcheck_output.final_eval {
        return Err(VerifyError::OpeningFailed {
            error: "permutation sumcheck endpoint mismatch".into(),
        });
    }

    // Absorb claimed evaluations, derive α, witness_at_cross, γ.
    transcript.absorb_field(C::scalar_to_base(&proof.z_at_r).unwrap());
    transcript.absorb_field(C::scalar_to_base(&proof.z_perm_at_r).unwrap());

    let alpha: Vec<C::ScalarExt> = squeeze_challenge_vector::<C>(transcript, params.k_w);

    transcript.absorb_field(C::scalar_to_base(&proof.witness_at_cross).unwrap());

    let gamma: C::ScalarExt = squeeze_single::<C>(transcript);

    // Build all data structures needed for IPA verification.
    let z_commit = reconstruct_z_commit::<C>(
        instances,
        params.num_instances,
        &proof.z_witness_shifted_commit,
        ipa_params,
    );

    let sigma_inv = build_sigma_inv(&params.permutation);
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);
    let b_perm = build_b_perm(&b_eq, &sigma_inv);
    let b_cross = eq_evals_on_hypercube(&alpha);
    let b_shifted_cross = build_b_shifted_cross(&b_cross, z_len, params.num_instances);

    let b_triple = build_b_triple(&b_eq, &b_perm, &b_shifted_cross, gamma);

    let gamma_sq = gamma * gamma;
    let v_triple =
        proof.z_at_r + gamma * proof.z_perm_at_r + gamma_sq * proof.witness_at_cross;

    Ok(VerifierContext {
        z_commit,
        v_triple,
        b_triple,
        b_cross,
    })
}

// =====================================================================
// Prover
// =====================================================================

/// Data needed to feed the IPA proving step for one chunk's permutation slot.
///
/// For each slot, contains everything the IPA needs: the polynomial `f`,
/// the evaluation basis `b`, the commitment `commit`, and the claimed value.
#[derive(Clone, Debug)]
pub struct PermIpaSlotData<C: CurveAffine> {
    /// The "z" triple-batched slot: opens z at three points combined.
    pub z_triple: ChunkIpaSlot<C>,
    /// The "cross" slot: opens U.W_commitments[0] for cross-consistency.
    pub cross: ChunkIpaSlot<C>,
}

/// Per-chunk permutation proof data, WITHOUT IPA openings.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct PermPartialProof<C: CurveAffine> {
    pub z_witness_shifted_commit: C,
    pub sumcheck_proof: SumcheckProof<C::ScalarExt>,
    pub z_at_r: C::ScalarExt,
    pub z_perm_at_r: C::ScalarExt,
    pub witness_at_cross: C::ScalarExt,
}

/// Partial prover: runs sumcheck and computes everything needed for the
/// IPA openings, but doesn't run the IPAs themselves.
///
/// Returns:
///   - PermPartialProof: data the verifier sees (and absorbs into transcript).
///   - PermIpaSlotData: IPA inputs (for the caller to run IPAs or batch them).
#[instrument(name = "prove_secondary_permutation_partial", skip_all)]
pub fn prove_secondary_permutation_partial<C: CurveAffine>(
    params: &PermutationParams,
    instances: &[C::ScalarExt],
    witness_flat: &[C::ScalarExt],
    U_W_commitment: &C,
    ipa_params: &IpaParams<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> (PermPartialProof<C>, PermIpaSlotData<C>)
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

    // ----------------------------------------------------------------
    // Phase 1: Build z, z_perm, witness_padded.
    // ----------------------------------------------------------------
    let (z, z_perm, witness_padded) =
        build_z_and_witness::<C>(params, instances, witness_flat, z_len, n_w);

    // ----------------------------------------------------------------
    // Phase 2: Commit z under shifted generators, absorb commitments.
    // ----------------------------------------------------------------
    let shifted_gens = &ipa_params.ck[num_instances..num_instances + n_w];
    let z_witness_shifted_commit: C =
        best_multiexp(&witness_padded, shifted_gens).to_affine();

    transcript.absorb_point(U_W_commitment);
    transcript.absorb_point(&z_witness_shifted_commit);

    // ----------------------------------------------------------------
    // Phase 3: Sumcheck.
    // ----------------------------------------------------------------
    let rho = squeeze_challenge_vector::<C>(transcript, params.k_z);

    let (sumcheck_proof, sumcheck_output, z_at_r, z_perm_at_r) =
        run_permutation_sumcheck::<C>(z.clone(), z_perm, &rho, params.k_z, transcript);

    // ----------------------------------------------------------------
    // Phase 4: Derive α, witness_at_cross, γ.
    // ----------------------------------------------------------------
    transcript.absorb_field(C::scalar_to_base(&z_at_r).unwrap());
    transcript.absorb_field(C::scalar_to_base(&z_perm_at_r).unwrap());

    let alpha = squeeze_challenge_vector::<C>(transcript, params.k_w);
    let witness_at_cross = evaluate_mle(&witness_padded, &alpha);
    transcript.absorb_field(C::scalar_to_base(&witness_at_cross).unwrap());

    let gamma = squeeze_single::<C>(transcript);

    // ----------------------------------------------------------------
    // Phase 5: Build b_triple for the z opening.
    // ----------------------------------------------------------------
    let sigma_inv = build_sigma_inv(&params.permutation);
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);
    let b_perm = build_b_perm(&b_eq, &sigma_inv);
    let b_cross = eq_evals_on_hypercube(&alpha);
    let b_shifted_cross = build_b_shifted_cross(&b_cross, z_len, num_instances);
    let b_triple = build_b_triple(&b_eq, &b_perm, &b_shifted_cross, gamma);

    let gamma_sq = gamma * gamma;
    let v_triple =
        z_at_r + gamma * z_perm_at_r + gamma_sq * witness_at_cross;

    // ----------------------------------------------------------------
    // Phase 6: Build z_commit (the IPA commitment for z opening).
    // ----------------------------------------------------------------
    let z_commit = reconstruct_z_commit::<C>(
        instances,
        num_instances,
        &z_witness_shifted_commit,
        ipa_params,
    );

    // ----------------------------------------------------------------
    // Phase 7: Assemble IPA slot data.
    // ----------------------------------------------------------------
    let z_triple_slot = ChunkIpaSlot {
        f: z,
        b: b_triple,
        commit: z_commit,
        value: v_triple,
    };

    let cross_slot = ChunkIpaSlot {
        f: witness_padded,
        b: b_cross,
        commit: *U_W_commitment,
        value: witness_at_cross,
    };

    let partial = PermPartialProof {
        z_witness_shifted_commit,
        sumcheck_proof,
        z_at_r,
        z_perm_at_r,
        witness_at_cross,
    };

    let ipa_data = PermIpaSlotData {
        z_triple: z_triple_slot,
        cross: cross_slot,
    };

    (partial, ipa_data)
}

/// Original full prover: runs partial + IPAs to produce the legacy
/// SecondaryPermutationProof. Wraps prove_secondary_permutation_partial.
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

    let (partial, ipa_data) = prove_secondary_permutation_partial(
        params,
        instances,
        witness_flat,
        U_W_commitment,
        ipa_params,
        transcript,
    );

    // Run the two IPA openings immediately.
    let z_gens = &ipa_params.ck[..z_len];
    let z_triple_batched_opening = ipa_prove_single_with_generators(
        z_gens,
        &ipa_params.aux,
        &ipa_data.z_triple.f,
        &ipa_data.z_triple.b,
        transcript,
    );

    let unshifted_gens = &ipa_params.ck[..n_w];
    let cross_opening_W = ipa_prove_single_with_generators(
        unshifted_gens,
        &ipa_params.aux,
        &ipa_data.cross.f,
        &ipa_data.cross.b,
        transcript,
    );

    SecondaryPermutationProof {
        z_witness_shifted_commit: partial.z_witness_shifted_commit,
        sumcheck_proof: partial.sumcheck_proof,
        z_at_r: partial.z_at_r,
        z_perm_at_r: partial.z_perm_at_r,
        witness_at_cross: partial.witness_at_cross,
        z_triple_batched_opening,
        cross_opening_W,
    }
}
/// Build z, z_perm, and the padded witness vectors from raw inputs.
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

    let witness_padded: Vec<C::ScalarExt> = {
        let mut w = witness_flat.to_vec();
        w.resize(n_w, C::ScalarExt::ZERO);
        w
    };

    let z_perm: Vec<C::ScalarExt> = (0..z_len).map(|i| z[params.permutation[i]]).collect();

    (z, z_perm, witness_padded)
}

/// Run the permutation sumcheck and return the proof + extracted evaluations.
fn run_permutation_sumcheck<C: CurveAffine>(
    z: Vec<C::ScalarExt>,
    z_perm: Vec<C::ScalarExt>,
    rho: &[C::ScalarExt],
    k_z: usize,
    transcript: &mut impl ROTrait<C::Base>,
) -> (
    SumcheckProof<C::ScalarExt>,
    SumcheckOutput<C::ScalarExt>,
    C::ScalarExt,
    C::ScalarExt,
)
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + Send + Sync + FromUniformBytes<64>,
{
    let mut polys = vec![eq_evals_on_hypercube(rho), z, z_perm];

    let combine = |inputs: &[C::ScalarExt]| -> C::ScalarExt {
        inputs[0] * (inputs[1] - inputs[2])
    };

    let (proof, output) = sumcheck_prove::<C, _>(
        &mut polys,
        2, // sumcheck degree: eq(1) * (z - z_perm)(1) = 2
        combine,
        C::ScalarExt::ZERO,
        k_z,
        transcript,
    );

    let z_at_r = polys[1][0];
    let z_perm_at_r = polys[2][0];

    (proof, output, z_at_r, z_perm_at_r)
}

// =====================================================================
// Verifier
// =====================================================================

/// Verifier inputs for one chunk's permutation IPA openings.
#[derive(Clone, Debug)]
pub struct PermIpaVerifyData<C: CurveAffine> {
    pub z_triple: ChunkIpaVerifyInput<C>,
    pub cross: ChunkIpaVerifyInput<C>,
}

/// Partial verifier: runs reconstructions and sumcheck verification,
/// returns the IPA verify inputs. The IPA verifications are then run
/// externally (either individually or batched across chunks).
#[instrument(name = "verify_secondary_permutation_partial", skip_all)]
pub fn verify_secondary_permutation_partial<C: CurveAffine>(
    params: &PermutationParams,
    instances: &[C::ScalarExt],
    U_W_commitment: &C,
    ipa_params: &IpaParams<C>,
    partial: &PermPartialProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<PermIpaVerifyData<C>, VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let z_len = 1usize << params.k_z;
    let num_instances = params.num_instances;

    if params.permutation.len() != z_len {
        return Err(VerifyError::OpeningFailed {
            error: "permutation length mismatch".into(),
        });
    }

    transcript.absorb_point(U_W_commitment);
    transcript.absorb_point(&partial.z_witness_shifted_commit);

    let rho = squeeze_challenge_vector::<C>(transcript, params.k_z);

    let sumcheck_output = sumcheck_verify::<C>(
        &partial.sumcheck_proof,
        C::ScalarExt::ZERO,
        2,
        params.k_z,
        transcript,
    )?;

    let eq_at_r = eq(&sumcheck_output.challenges, &rho);
    let expected = eq_at_r * (partial.z_at_r - partial.z_perm_at_r);
    if expected != sumcheck_output.final_eval {
        return Err(VerifyError::OpeningFailed {
            error: "permutation sumcheck endpoint mismatch".into(),
        });
    }

    transcript.absorb_field(C::scalar_to_base(&partial.z_at_r).unwrap());
    transcript.absorb_field(C::scalar_to_base(&partial.z_perm_at_r).unwrap());

    let alpha = squeeze_challenge_vector::<C>(transcript, params.k_w);
    transcript.absorb_field(C::scalar_to_base(&partial.witness_at_cross).unwrap());
    let gamma = squeeze_single::<C>(transcript);

    let z_commit = reconstruct_z_commit::<C>(
        instances,
        num_instances,
        &partial.z_witness_shifted_commit,
        ipa_params,
    );

    let sigma_inv = build_sigma_inv(&params.permutation);
    let b_eq = eq_evals_on_hypercube(&sumcheck_output.challenges);
    let b_perm = build_b_perm(&b_eq, &sigma_inv);
    let b_cross = eq_evals_on_hypercube(&alpha);
    let b_shifted_cross = build_b_shifted_cross(&b_cross, z_len, num_instances);
    let b_triple = build_b_triple(&b_eq, &b_perm, &b_shifted_cross, gamma);

    let gamma_sq = gamma * gamma;
    let v_triple = partial.z_at_r + gamma * partial.z_perm_at_r + gamma_sq * partial.witness_at_cross;

    Ok(PermIpaVerifyData {
        z_triple: ChunkIpaVerifyInput {
            b: b_triple,
            commit: z_commit,
            value: v_triple,
        },
        cross: ChunkIpaVerifyInput {
            b: b_cross,
            commit: *U_W_commitment,
            value: partial.witness_at_cross,
        },
    })
}

/// Original verifier: runs partial verify + IPA verifications individually.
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

    let partial = PermPartialProof {
        z_witness_shifted_commit: proof.z_witness_shifted_commit,
        sumcheck_proof: proof.sumcheck_proof.clone(),
        z_at_r: proof.z_at_r,
        z_perm_at_r: proof.z_perm_at_r,
        witness_at_cross: proof.witness_at_cross,
    };

    let verify_data = verify_secondary_permutation_partial(
        params,
        instances,
        U_W_commitment,
        ipa_params,
        &partial,
        transcript,
    )?;

    let z_gens = &ipa_params.ck[..z_len];
    ipa_verify_single_with_generators(
        z_gens,
        &ipa_params.aux,
        verify_data.z_triple.commit,
        verify_data.z_triple.value,
        &verify_data.z_triple.b,
        &proof.z_triple_batched_opening,
        transcript,
    )?;

    let unshifted_gens = &ipa_params.ck[..n_w];
    ipa_verify_single_with_generators(
        unshifted_gens,
        &ipa_params.aux,
        verify_data.cross.commit,
        verify_data.cross.value,
        &verify_data.cross.b,
        &proof.cross_opening_W,
        transcript,
    )?;

    Ok(())
}

// =====================================================================
// Verifier: deferred (pushes into MsmAccumulator for batched finalization)
// =====================================================================

#[instrument(name = "verify_secondary_permutation_deferred", skip_all)]
pub fn verify_secondary_permutation_deferred<C: CurveAffine, RO: ROTrait<C::Base>>(
    params: &PermutationParams,
    instances: &[C::ScalarExt],
    U_W_commitment: &C,
    ipa_params: &IpaParams<C>,
    proof: &SecondaryPermutationProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
    accumulator: &mut MsmAccumulator<C, RO>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    let z_len = 1usize << params.k_z;
    let n_w = 1usize << params.k_w;

    let partial = PermPartialProof {
        z_witness_shifted_commit: proof.z_witness_shifted_commit,
        sumcheck_proof: proof.sumcheck_proof.clone(),
        z_at_r: proof.z_at_r,
        z_perm_at_r: proof.z_perm_at_r,
        witness_at_cross: proof.witness_at_cross,
    };

    let verify_data = verify_secondary_permutation_partial(
        params,
        instances,
        U_W_commitment,
        ipa_params,
        &partial,
        transcript,
    )?;

    let z_gens = &ipa_params.ck[..z_len];
    let z_deferred = ipa_verify_single_deferred(
        z_gens,
        0,
        &ipa_params.aux,
        verify_data.z_triple.commit,
        verify_data.z_triple.value,
        &verify_data.z_triple.b,
        &proof.z_triple_batched_opening,
        transcript,
    )?;
    accumulator.add(z_deferred)?;

    let unshifted_gens = &ipa_params.ck[..n_w];
    let cross_deferred = ipa_verify_single_deferred(
        unshifted_gens,
        0,
        &ipa_params.aux,
        verify_data.cross.commit,
        verify_data.cross.value,
        &verify_data.cross.b,
        &proof.cross_opening_W,
        transcript,
    )?;
    accumulator.add(cross_deferred)?;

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
        let U_W_commitment: G1Affine = best_multiexp(&witness, &ipa_params.ck[..n_w]).to_affine();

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
        let U_W_commitment_fake: G1Affine = best_multiexp(&fake, &ipa_params.ck[..n_w]).to_affine();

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

        let instances: Vec<Fr> = (0..num_instances)
            .map(|_| Fr::from(rng.next_u64()))
            .collect();
        let witness: Vec<Fr> = (0..n_w).map(|_| Fr::from(rng.next_u64())).collect();

        let z_len_unpadded: usize = num_instances + n_w;
        let k_z = z_len_unpadded.next_power_of_two().trailing_zeros() as usize;
        let z_len = 1 << k_z;
        let sigma: Vec<usize> = (0..z_len).collect();

        let (_ck, ipa_params) = setup_ck(z_len);
        let U_W_commitment: G1Affine = best_multiexp(&witness, &ipa_params.ck[..n_w]).to_affine();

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
