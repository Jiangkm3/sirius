//! Cross-chunk batched IVC proof artifact.
//!
//! Produces ONE artifact covering K IVC runs whose proof size grows
//! logarithmically with K (for the secondary side). The primary decider
//! is per-chunk (unchanged from the single-chunk flow).
//!
//! Architecture:
//!   - Per chunk: primary decider proof + secondary "partial" proofs
//!     (sumcheck + commitments + claimed evaluations).
//!   - Cross-chunk: 22 batched IPAs covering all K chunks' IPA slots.

use std::ops::Deref;

use halo2_proofs::{
    arithmetic::{best_multiexp, CurveAffine},
    halo2curves::{
        ff::{PrimeField, PrimeFieldBits},
        group::{prime::PrimeCurveAffine, Curve},
    },
};
use serde::{Deserialize, Serialize};
use tracing::{debug, instrument};

use crate::{
    ff::{FromUniformBytes, WithSmallOrderMulGroup},
    ivc::{
        Instances, SangriaIVC as IVC, StepCircuit, sangria::{
            PublicParams, consistency_markers_computation::ConsistencyMarkerComputation, incrementally_verifiable_computation::{
                Error, IvcCurveCycle, VerificationError, get_consistency_marker_input, get_consistency_marker_output
            }
        }
    },
    main_gate::MainGateConfig,
    nifs::sangria::{
        CONSISTENCY_MARKERS_COUNT, GateDeciderProof, GateDeciderProverParam, GateDeciderVerifierParam, GetConsistencyMarkers, VanillaFS, accumulator::{FoldablePlonkInstance, RelaxedPlonkInstance, RelaxedPlonkTrace}, batched_ipa::{
            BatchedIpaInputs, BatchedIpaProof, BatchedIpaVerifyInputs, ChunkIpaSlot, ChunkIpaVerifyInput, batched_ipa_prove, batched_ipa_verify
        }, ipa::IpaParams, secondary_decider::{
            GateIdentityParams, batched_gate::{
                BatchedGateChunkInput, BatchedGateProof, prove_batched_gate_identity, verify_batched_gate_identity
            }, build_gate_identity_params, gate::{GateIpaSlotData, build_secondary_perm_params}, permutation::{
                PermIpaSlotData, PermPartialProof, prove_secondary_permutation_partial, verify_secondary_permutation_partial
            }
        }
    },
    poseidon::{ROPair, ROTrait},
};

// =====================================================================
// Artifact structure
// =====================================================================

/// Per-chunk public data: everything EXCEPT the secondary IPA openings.
#[derive(Serialize, Deserialize)]
#[serde(
    bound(serialize = "
    C1: Serialize, C2: Serialize,
    C1::ScalarExt: Serialize, C2::ScalarExt: Serialize,
"),
    bound(deserialize = "
    C1: Deserialize<'de>, C2: Deserialize<'de>,
    C1::ScalarExt: Deserialize<'de>, C2::ScalarExt: Deserialize<'de>,
")
)]
pub struct ChunkPublicData<const A1: usize, const A2: usize, C1, C2>
where
    C1: CurveAffine + Serialize,
    C2: CurveAffine + Serialize,
{
    // Primary side (per-chunk).
    pub primary_relaxed_instance: RelaxedPlonkInstance<C1, { CONSISTENCY_MARKERS_COUNT }>,
    pub primary_decider_proof: GateDeciderProof<C1>,
    pub primary_pub_instances: Vec<Instances<C1::Scalar>>,
    #[serde(with = "serde_arrays")]
    pub primary_z_0: [C1::Scalar; A1],
    #[serde(with = "serde_arrays")]
    pub primary_z_i: [C1::Scalar; A1],

    // Secondary instance/markers.
    pub secondary_relaxed_instance: RelaxedPlonkInstance<C2, { CONSISTENCY_MARKERS_COUNT }>,
    pub secondary_pub_instances: Vec<Instances<C2::Scalar>>,
    #[serde(with = "serde_arrays")]
    pub secondary_z_0: [C2::Scalar; A2],
    #[serde(with = "serde_arrays")]
    pub secondary_z_i: [C2::Scalar; A2],
    pub dangling_secondary_instance: FoldablePlonkInstance<C2, { CONSISTENCY_MARKERS_COUNT }>,
    pub num_steps: usize,

    // Permutation partials stay PER-CHUNK (gate moved out to batched).
    pub secondary_acc_perm_partial: PermPartialProof<C2>,
    pub secondary_dangling_perm_partial: PermPartialProof<C2>,
}

/// Batched gate proofs: one per side, each covering all K chunks.
#[derive(Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedGates<C: CurveAffine> {
    pub acc_gate: BatchedGateProof<C>,
    pub dangling_gate: BatchedGateProof<C>,
}

/// Permutation IPAs batched across chunks (unchanged from Phase 3b).
#[derive(Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedPermIpas<C: CurveAffine> {
    pub acc_perm_z_triple: BatchedIpaProof<C>,
    pub acc_perm_cross: BatchedIpaProof<C>,
    pub dangling_perm_z_triple: BatchedIpaProof<C>,
    pub dangling_perm_cross: BatchedIpaProof<C>,
}

/// Batched IVC proof artifact: K chunks' data plus 22 batched IPAs.
///
/// Size scales as O(K · S_chunk + log(K)) where S_chunk is per-chunk public
/// data (~75 KB) and the log(K) term is from the batched IPAs.
#[derive(Serialize, Deserialize)]
#[serde(
    bound(serialize = "
    C1: Serialize, C2: Serialize,
    C1::ScalarExt: Serialize, C2::ScalarExt: Serialize,
"),
    bound(deserialize = "
    C1: Deserialize<'de>, C2: Deserialize<'de>,
    C1::ScalarExt: Deserialize<'de>, C2::ScalarExt: Deserialize<'de>,
")
)]
pub struct BatchedIvcProofArtifact<const A1: usize, const A2: usize, C1, C2>
where
    C1: CurveAffine + Serialize,
    C2: CurveAffine + Serialize,
{
    pub chunks: Vec<ChunkPublicData<A1, A2, C1, C2>>,
    pub batched_gates: BatchedGates<C2>,
    pub batched_perm_ipas: BatchedPermIpas<C2>,
}

impl<const A1: usize, const A2: usize, C1, C2> BatchedIvcProofArtifact<A1, A2, C1, C2>
where
    C1: CurveAffine + Serialize,
    C1::ScalarExt: Serialize,
    [C1::ScalarExt; A1]: Serialize,
    C2: CurveAffine + Serialize,
    C2::ScalarExt: Serialize,
    [C2::ScalarExt; A2]: Serialize,
{
    pub fn num_chunks(&self) -> usize {
        self.chunks.len()
    }
    pub fn get_total_size(&self) -> usize {
        bincode::serialized_size(self).unwrap() as usize
    }
    pub fn get_chunks_size(&self) -> usize {
        bincode::serialized_size(&self.chunks).unwrap() as usize
    }
    pub fn get_batched_gates_size(&self) -> usize {
        bincode::serialized_size(&self.batched_gates).unwrap() as usize
    }
    pub fn get_batched_perm_ipas_size(&self) -> usize {
        bincode::serialized_size(&self.batched_perm_ipas).unwrap() as usize
    }
}

// =====================================================================
// Transcript helpers
// =====================================================================

/// Build a fresh transcript dedicated to a specific batched IPA slot.
///
/// Each slot uses an independent transcript seeded with a slot-specific
/// label. This keeps γ values across slots independent.
fn fresh_slot_transcript<C: CurveAffine, RO: ROTrait<C::Base>>(
    ro_constant: <RO as ROTrait<C::Base>>::Constants,
    slot_label: &[u8],
) -> RO
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
{
    let mut t = <RO as ROTrait<C::Base>>::new(ro_constant);
    for &byte in slot_label {
        // Absorb each label byte as a field element.
        // The exact encoding doesn't matter, only that it's deterministic
        // and distinguishes different slot labels.
        t.absorb_field(C::Base::from(byte as u64));
    }
    t
}

// =====================================================================
// Prover orchestrator
// =====================================================================

/// Per-chunk slot data accumulated during the first prover phase.
struct PerChunkSlots<C: CurveAffine> {
    acc_gate: GateIpaSlotData<C>,
    acc_perm: PermIpaSlotData<C>,
    dangling_gate: GateIpaSlotData<C>,
    dangling_perm: PermIpaSlotData<C>,
}

/// Produce a batched IVC proof artifact for K IVCs.
///
/// All K IVCs must use the same public parameters (same generators, same
/// step circuit configuration). K must be a power of 2.
#[instrument(name = "produce_batched_proof_artifact", skip_all)]
pub fn produce_batched_proof_artifact<
    const A1: usize,
    const A2: usize,
    const T: usize,
    Cycle,
    SC1,
    SC2,
    RP1,
    RP2,
>(
    pp: &PublicParams<A1, A2, T, Cycle::C1, Cycle::C2, SC1, SC2, RP1, RP2>,
    primary_decider_pp: &GateDeciderProverParam<Cycle::C1>,
    ivcs: &[IVC<A1, A2, Cycle, SC1, SC2>],
) -> Result<BatchedIvcProofArtifact<A1, A2, Cycle::C1, Cycle::C2>, Error>
where
    Cycle: IvcCurveCycle,
    SC1: StepCircuit<A1, <Cycle::C1 as PrimeCurveAffine>::Scalar>,
    SC2: StepCircuit<A2, <Cycle::C2 as PrimeCurveAffine>::Scalar>,
    RP1: ROPair<<Cycle::C1 as PrimeCurveAffine>::Scalar, Config = MainGateConfig<T>>,
    RP2: ROPair<<Cycle::C2 as PrimeCurveAffine>::Scalar, Config = MainGateConfig<T>>,
{
    let k_chunks = ivcs.len();
    assert!(k_chunks.is_power_of_two() && k_chunks > 0);

    let secondary_ipa_params = IpaParams::from_ck(pp.secondary.arc_ck());
    let k_secondary = pp.secondary.k_table_size() as usize;
    let n_secondary = 1usize << k_secondary;

    let gate_params = build_gate_identity_params(pp.secondary.S(), k_secondary);
    let perm_data = &pp.secondary.S().permutation_data;
    let perm_params = build_secondary_perm_params(pp.secondary.S(), perm_data, k_secondary);

    let z_len = 1usize << perm_params.k_z;
    let n_w = 1usize << perm_params.k_w;

    // ----------------------------------------------------------------
    // Phase 1: Per-chunk work.
    //   - Primary decider.
    //   - Build gate chunk inputs (for batched gate) for both sides.
    //   - Run permutation partial provers (per-chunk) for both sides,
    //     gathering their IPA slot data for cross-chunk IPA batching.
    // ----------------------------------------------------------------
    let mut chunks_public: Vec<ChunkPublicData<A1, A2, Cycle::C1, Cycle::C2>> =
        Vec::with_capacity(k_chunks);

    // Gate inputs for the batched gate (both sides).
    let mut acc_gate_inputs: Vec<BatchedGateChunkInput<Cycle::C2>> = Vec::with_capacity(k_chunks);
    let mut acc_gate_commits: Vec<Vec<Cycle::C2>> = Vec::with_capacity(k_chunks);
    let mut dangling_gate_inputs: Vec<BatchedGateChunkInput<Cycle::C2>> =
        Vec::with_capacity(k_chunks);
    let mut dangling_gate_commits: Vec<Vec<Cycle::C2>> = Vec::with_capacity(k_chunks);

    // Permutation IPA slot data (per chunk), for cross-chunk batching.
    let mut acc_perm_z_triple_slots: Vec<ChunkIpaSlot<Cycle::C2>> = Vec::with_capacity(k_chunks);
    let mut acc_perm_cross_slots: Vec<ChunkIpaSlot<Cycle::C2>> = Vec::with_capacity(k_chunks);
    let mut dangling_perm_z_triple_slots: Vec<ChunkIpaSlot<Cycle::C2>> =
        Vec::with_capacity(k_chunks);
    let mut dangling_perm_cross_slots: Vec<ChunkIpaSlot<Cycle::C2>> = Vec::with_capacity(k_chunks);

    for ivc in ivcs {
        // ---- Primary decider ----
        let primary_decider_proof = {
            let mut transcript = RP2::OffCircuit::new(pp.secondary.params().ro_constant().clone());
            VanillaFS::<Cycle::C1, { CONSISTENCY_MARKERS_COUNT }>::prove_decider(
                primary_decider_pp,
                &ivc.primary_layout,
                &ivc.primary.relaxed_trace,
                &mut transcript,
            )?
        };

        // ---- Build gate chunk inputs (accumulator side) ----
        let acc_relaxed = &ivc.secondary.relaxed_trace;
        let (acc_input, acc_commits) = build_gate_chunk_input::<Cycle::C2>(
            acc_relaxed,
            &gate_params,
            &secondary_ipa_params,
            n_secondary,
        );
        acc_gate_inputs.push(acc_input);
        acc_gate_commits.push(acc_commits);

        // ---- Build gate chunk inputs (dangling side) ----
        let dangling_as_relaxed =
            RelaxedPlonkTrace::from_regular(ivc.secondary_trace[0].clone(), k_secondary);
        let (dangling_input, dangling_commits) = build_gate_chunk_input::<Cycle::C2>(
            &dangling_as_relaxed,
            &gate_params,
            &secondary_ipa_params,
            n_secondary,
        );
        dangling_gate_inputs.push(dangling_input);
        dangling_gate_commits.push(dangling_commits);

        // ---- Permutation partial (accumulator) ----
        let (acc_perm_partial, acc_perm_ipa) = {
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            let instances: Vec<<Cycle::C2 as CurveAffine>::ScalarExt> =
                acc_relaxed.U.consistency_markers.to_vec();
            prove_secondary_permutation_partial::<Cycle::C2>(
                &perm_params,
                &instances,
                &acc_relaxed.W.W[0],
                &acc_relaxed.U.W_commitments[0],
                &secondary_ipa_params,
                &mut transcript,
            )
        };
        acc_perm_z_triple_slots.push(acc_perm_ipa.z_triple);
        acc_perm_cross_slots.push(acc_perm_ipa.cross);

        // ---- Permutation partial (dangling) ----
        let (dangling_perm_partial, dangling_perm_ipa) = {
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            let markers =
                GetConsistencyMarkers::<{ CONSISTENCY_MARKERS_COUNT }, _>::get_consistency_markers(
                    &ivc.secondary_trace[0].u,
                );
            let instances: Vec<<Cycle::C2 as CurveAffine>::ScalarExt> = markers.to_vec();
            prove_secondary_permutation_partial::<Cycle::C2>(
                &perm_params,
                &instances,
                &ivc.secondary_trace[0].w.W[0],
                &ivc.secondary_trace[0].u.W_commitments[0],
                &secondary_ipa_params,
                &mut transcript,
            )
        };
        dangling_perm_z_triple_slots.push(dangling_perm_ipa.z_triple);
        dangling_perm_cross_slots.push(dangling_perm_ipa.cross);

        chunks_public.push(ChunkPublicData {
            primary_relaxed_instance: ivc.primary.relaxed_trace.U.clone(),
            primary_decider_proof,
            primary_pub_instances: ivc.primary.pub_instances.clone(),
            primary_z_0: ivc.primary.z_0,
            primary_z_i: ivc.primary.z_i,
            secondary_relaxed_instance: ivc.secondary.relaxed_trace.U.clone(),
            secondary_pub_instances: ivc.secondary.pub_instances.clone(),
            secondary_z_0: ivc.secondary.z_0,
            secondary_z_i: ivc.secondary.z_i,
            dangling_secondary_instance: FoldablePlonkInstance::new(
                ivc.secondary_trace[0].u.deref().clone(),
            )
            .expect("dangling instance is foldable"),
            num_steps: ivc.step,
            secondary_acc_perm_partial: acc_perm_partial,
            secondary_dangling_perm_partial: dangling_perm_partial,
        });
    }

    // ----------------------------------------------------------------
    // Phase 2: Batched gate proofs (one per side), each on ONE shared transcript.
    // ----------------------------------------------------------------
    let acc_gate = {
        let mut transcript = fresh_slot_transcript::<Cycle::C2, RP1::OffCircuit>(
            pp.primary.params().ro_constant().clone(),
            b"batched_acc_gate",
        );
        prove_batched_gate_identity::<Cycle::C2>(
            &gate_params,
            &acc_gate_inputs,
            &acc_gate_commits,
            pp.secondary.S(),
            &secondary_ipa_params,
            &mut transcript,
        )
    };

    let dangling_gate = {
        let mut transcript = fresh_slot_transcript::<Cycle::C2, RP1::OffCircuit>(
            pp.primary.params().ro_constant().clone(),
            b"batched_dangling_gate",
        );
        prove_batched_gate_identity::<Cycle::C2>(
            &gate_params,
            &dangling_gate_inputs,
            &dangling_gate_commits,
            pp.secondary.S(),
            &secondary_ipa_params,
            &mut transcript,
        )
    };

    // ----------------------------------------------------------------
    // Phase 3: Batched permutation IPAs (one per slot), unchanged from 3b.
    // ----------------------------------------------------------------
    let run_perm_slot =
        |slot_data: &[ChunkIpaSlot<Cycle::C2>], gens: &[Cycle::C2], label: &[u8]| {
            let inputs = BatchedIpaInputs {
                generators: gens,
                aux: &secondary_ipa_params.aux,
                f_chunks: slot_data.iter().map(|s| s.f.clone()).collect(),
                b_chunks: slot_data.iter().map(|s| s.b.clone()).collect(),
                commits: slot_data.iter().map(|s| s.commit).collect(),
                values: slot_data.iter().map(|s| s.value).collect(),
            };
            let mut transcript = fresh_slot_transcript::<Cycle::C2, RP1::OffCircuit>(
                pp.primary.params().ro_constant().clone(),
                label,
            );
            batched_ipa_prove(&inputs, &mut transcript)
        };

    let batched_perm_ipas = BatchedPermIpas {
        acc_perm_z_triple: run_perm_slot(
            &acc_perm_z_triple_slots,
            &secondary_ipa_params.ck[..z_len],
            b"acc_perm_z_triple",
        ),
        acc_perm_cross: run_perm_slot(
            &acc_perm_cross_slots,
            &secondary_ipa_params.ck[..n_w],
            b"acc_perm_cross",
        ),
        dangling_perm_z_triple: run_perm_slot(
            &dangling_perm_z_triple_slots,
            &secondary_ipa_params.ck[..z_len],
            b"dangling_perm_z_triple",
        ),
        dangling_perm_cross: run_perm_slot(
            &dangling_perm_cross_slots,
            &secondary_ipa_params.ck[..n_w],
            b"dangling_perm_cross",
        ),
    };

    Ok(BatchedIvcProofArtifact {
        chunks: chunks_public,
        batched_gates: BatchedGates {
            acc_gate,
            dangling_gate,
        },
        batched_perm_ipas,
    })
}

/// Build a BatchedGateChunkInput + advice commitments from a relaxed trace.
fn build_gate_chunk_input<C: CurveAffine>(
    trace: &RelaxedPlonkTrace<C, CONSISTENCY_MARKERS_COUNT>,
    gate_params: &GateIdentityParams<C::ScalarExt>,
    ipa_params: &IpaParams<C>,
    n: usize,
) -> (BatchedGateChunkInput<C>, Vec<C>)
where
    C::ScalarExt: PrimeField,
{
    let num_witness = gate_params.num_witness_cols;
    let witness_flat = trace.W.W[0].clone();
    let e_col = trace.W.E.clone();

    let witness_columns = crate::nifs::sangria::secondary_decider::gate::split_witness_columns::<
        C::ScalarExt,
    >(&witness_flat, num_witness, n);
    let advice_commits: Vec<C> = witness_columns
        .iter()
        .enumerate()
        .map(|(col_idx, col)| {
            let gens = &ipa_params.ck[col_idx * n..(col_idx + 1) * n];
            best_multiexp(col, gens).to_affine()
        })
        .collect();

    let input = BatchedGateChunkInput {
        witness_flat,
        e_col: e_col.to_vec(),
        challenges: trace.U.challenges.clone(),
        u: trace.U.u,
        e_commitment: trace.U.E_commitment,
    };

    (input, advice_commits)
}
// =====================================================================
// Verifier orchestrator
// =====================================================================

/// Verify a batched IVC proof artifact.
#[instrument(name = "verify_batched_ivc_externally", skip_all)]
pub fn verify_batched_ivc_externally<
    const A1: usize,
    const A2: usize,
    const T: usize,
    C1,
    C2,
    SC1,
    SC2,
    RP1,
    RP2,
>(
    pp: &PublicParams<A1, A2, T, C1, C2, SC1, SC2, RP1, RP2>,
    decider_vp: &GateDeciderVerifierParam<C1>,
    artifact: &BatchedIvcProofArtifact<A1, A2, C1, C2>,
) -> Result<(), Error>
where
    /* same bounds as verify_ivc_externally_batched */
    C1: CurveAffine<Base = <C2 as PrimeCurveAffine>::Scalar> + Serialize,
    C2: CurveAffine<Base = <C1 as PrimeCurveAffine>::Scalar> + Serialize,
    C1::ScalarExt: Serialize + WithSmallOrderMulGroup<3>,
    C2::ScalarExt: Serialize + WithSmallOrderMulGroup<3>,
    SC1: StepCircuit<A1, C1::Scalar>,
    SC2: StepCircuit<A2, C2::Scalar>,
    C1::Base: PrimeFieldBits + FromUniformBytes<64>,
    C2::Base: PrimeFieldBits + FromUniformBytes<64>,
    RP1: ROPair<C1::Scalar, Config = MainGateConfig<T>>,
    RP2: ROPair<C2::Scalar, Config = MainGateConfig<T>>,
    [C1::ScalarExt; A1]: Serialize,
    [C2::ScalarExt; A2]: Serialize,
{
    let k_chunks = artifact.chunks.len();
    if !k_chunks.is_power_of_two() || k_chunks == 0 {
        return Err(Error::VerifyFailed(vec![]));
    }

    let mut errors = vec![];

    let secondary_ipa_params = IpaParams::from_ck(pp.secondary.arc_ck());
    let k_secondary = pp.secondary.k_table_size() as usize;
    let gate_params = build_gate_identity_params(pp.secondary.S(), k_secondary);
    let perm_data = &pp.secondary.S().permutation_data;
    let perm_params = build_secondary_perm_params(pp.secondary.S(), perm_data, k_secondary);

    let z_len = 1usize << perm_params.k_z;
    let n_w = 1usize << perm_params.k_w;

    // ----------------------------------------------------------------
    // Phase 1: Per-chunk verification.
    //   - Primary decider.
    //   - Permutation partial verify (per chunk), collecting IPA verify inputs.
    //   - Consistency markers.
    //   - Collect per-chunk relaxed instances for the batched gate verify.
    // ----------------------------------------------------------------
    let mut acc_instances: Vec<RelaxedPlonkInstance<C2, { CONSISTENCY_MARKERS_COUNT }>> =
        Vec::with_capacity(k_chunks);
    let mut dangling_instances: Vec<RelaxedPlonkInstance<C2, { CONSISTENCY_MARKERS_COUNT }>> =
        Vec::with_capacity(k_chunks);

    let mut acc_perm_z_triple_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);
    let mut acc_perm_cross_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);
    let mut dangling_perm_z_triple_inputs: Vec<ChunkIpaVerifyInput<C2>> =
        Vec::with_capacity(k_chunks);
    let mut dangling_perm_cross_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);

    for chunk in &artifact.chunks {
        // Primary decider.
        {
            let mut transcript = RP2::OffCircuit::new(pp.secondary.params().ro_constant().clone());
            if let Err(e) = VanillaFS::<C1, { CONSISTENCY_MARKERS_COUNT }>::verify_decider(
                decider_vp,
                &chunk.primary_relaxed_instance,
                &chunk.primary_pub_instances,
                &chunk.primary_decider_proof,
                &mut transcript,
            ) {
                errors.push(VerificationError::NotSat {
                    err: e,
                    is_primary: true,
                    is_relaxed: true,
                });
            }
        }

        // Accumulator permutation partial verify.
        match {
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            let instances: Vec<C2::ScalarExt> = chunk
                .secondary_relaxed_instance
                .consistency_markers
                .to_vec();
            verify_secondary_permutation_partial::<C2>(
                &perm_params,
                &instances,
                &chunk.secondary_relaxed_instance.W_commitments[0],
                &secondary_ipa_params,
                &chunk.secondary_acc_perm_partial,
                &mut transcript,
            )
        } {
            Ok(vd) => {
                acc_perm_z_triple_inputs.push(vd.z_triple);
                acc_perm_cross_inputs.push(vd.cross);
            }
            Err(err) => errors.push(VerificationError::NotSat {
                err,
                is_primary: false,
                is_relaxed: true,
            }),
        }

        // Dangling permutation partial verify.
        let dangling_U = RelaxedPlonkInstance::<C2, { CONSISTENCY_MARKERS_COUNT }>::from(
            chunk.dangling_secondary_instance.clone(),
        );
        match {
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            let markers =
                GetConsistencyMarkers::<{ CONSISTENCY_MARKERS_COUNT }, _>::get_consistency_markers(
                    &chunk.dangling_secondary_instance,
                );
            verify_secondary_permutation_partial::<C2>(
                &perm_params,
                &markers.to_vec(),
                &chunk.dangling_secondary_instance.W_commitments[0],
                &secondary_ipa_params,
                &chunk.secondary_dangling_perm_partial,
                &mut transcript,
            )
        } {
            Ok(vd) => {
                dangling_perm_z_triple_inputs.push(vd.z_triple);
                dangling_perm_cross_inputs.push(vd.cross);
            }
            Err(err) => errors.push(VerificationError::NotSat {
                err,
                is_primary: false,
                is_relaxed: false,
            }),
        }

        // Consistency markers.
        if let Err(marker_errs) = verify_chunk_consistency_markers(pp, chunk) {
            errors.extend(marker_errs);
        }

        acc_instances.push(chunk.secondary_relaxed_instance.clone());
        dangling_instances.push(dangling_U);
    }

    if !errors.is_empty() {
        return Err(Error::VerifyFailed(errors));
    }

    // ----------------------------------------------------------------
    // Phase 2: Verify batched gate proofs (one per side).
    // ----------------------------------------------------------------
    {
        let mut transcript = fresh_slot_transcript::<C2, RP1::OffCircuit>(
            pp.primary.params().ro_constant().clone(),
            b"batched_acc_gate",
        );
        if let Err(err) = verify_batched_gate_identity::<C2>(
            &gate_params,
            &artifact.batched_gates.acc_gate,
            &acc_instances,
            pp.secondary.S(),
            &secondary_ipa_params,
            &mut transcript,
        ) {
            errors.push(VerificationError::NotSat {
                err,
                is_primary: false,
                is_relaxed: true,
            });
        }
    }
    {
        let mut transcript = fresh_slot_transcript::<C2, RP1::OffCircuit>(
            pp.primary.params().ro_constant().clone(),
            b"batched_dangling_gate",
        );
        if let Err(err) = verify_batched_gate_identity::<C2>(
            &gate_params,
            &artifact.batched_gates.dangling_gate,
            &dangling_instances,
            pp.secondary.S(),
            &secondary_ipa_params,
            &mut transcript,
        ) {
            errors.push(VerificationError::NotSat {
                err,
                is_primary: false,
                is_relaxed: false,
            });
        }
    }

    // ----------------------------------------------------------------
    // Phase 3: Verify batched permutation IPAs.
    // ----------------------------------------------------------------
    let verify_perm_slot = |slot_inputs: &[ChunkIpaVerifyInput<C2>],
                            gens: &[C2],
                            proof: &BatchedIpaProof<C2>,
                            label: &[u8]| {
        let inputs = BatchedIpaVerifyInputs {
            generators: gens,
            aux: &secondary_ipa_params.aux,
            b_chunks: slot_inputs.iter().map(|s| s.b.clone()).collect(),
            commits: slot_inputs.iter().map(|s| s.commit).collect(),
            values: slot_inputs.iter().map(|s| s.value).collect(),
        };
        let mut transcript = fresh_slot_transcript::<C2, RP1::OffCircuit>(
            pp.primary.params().ro_constant().clone(),
            label,
        );
        batched_ipa_verify(&inputs, proof, &mut transcript)
    };

    for (inputs, gens, proof, label) in [
        (
            &acc_perm_z_triple_inputs,
            &secondary_ipa_params.ck[..z_len],
            &artifact.batched_perm_ipas.acc_perm_z_triple,
            b"acc_perm_z_triple".as_slice(),
        ),
        (
            &acc_perm_cross_inputs,
            &secondary_ipa_params.ck[..n_w],
            &artifact.batched_perm_ipas.acc_perm_cross,
            b"acc_perm_cross".as_slice(),
        ),
        (
            &dangling_perm_z_triple_inputs,
            &secondary_ipa_params.ck[..z_len],
            &artifact.batched_perm_ipas.dangling_perm_z_triple,
            b"dangling_perm_z_triple".as_slice(),
        ),
        (
            &dangling_perm_cross_inputs,
            &secondary_ipa_params.ck[..n_w],
            &artifact.batched_perm_ipas.dangling_perm_cross,
            b"dangling_perm_cross".as_slice(),
        ),
    ] {
        let is_relaxed = label.starts_with(b"acc");
        if let Err(err) = verify_perm_slot(inputs, gens, proof, label) {
            errors.push(VerificationError::NotSat {
                err,
                is_primary: false,
                is_relaxed,
            });
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(Error::VerifyFailed(errors))
    }
}

/// Per-chunk consistency markers verification.
fn verify_chunk_consistency_markers<
    const A1: usize,
    const A2: usize,
    const T: usize,
    C1,
    C2,
    SC1,
    SC2,
    RP1,
    RP2,
>(
    pp: &PublicParams<A1, A2, T, C1, C2, SC1, SC2, RP1, RP2>,
    chunk: &ChunkPublicData<A1, A2, C1, C2>,
) -> Result<(), Vec<crate::ivc::sangria::incrementally_verifiable_computation::VerificationError>>
where
    C1: CurveAffine<Base = <C2 as PrimeCurveAffine>::Scalar> + Serialize,
    C2: CurveAffine<Base = <C1 as PrimeCurveAffine>::Scalar> + Serialize,
    C1::ScalarExt: Serialize,
    C2::ScalarExt: Serialize,
    SC1: StepCircuit<A1, C1::Scalar>,
    SC2: StepCircuit<A2, C2::Scalar>,
    C1::Base: PrimeFieldBits + FromUniformBytes<64>,
    C2::Base: PrimeFieldBits + FromUniformBytes<64>,
    RP1: ROPair<C1::Scalar, Config = MainGateConfig<T>>,
    RP2: ROPair<C2::Scalar, Config = MainGateConfig<T>>,
{
    use crate::ivc::sangria::incrementally_verifiable_computation::VerificationError;

    let mut errors = vec![];

    let primary_x0_expected = ConsistencyMarkerComputation::<
        '_,
        A1,
        C2,
        RP1::OffCircuit,
        { CONSISTENCY_MARKERS_COUNT },
    > {
        random_oracle_constant: pp.primary.params().ro_constant().clone(),
        public_params_hash: &pp.digest_2(),
        step: chunk.num_steps,
        z_0: &chunk.primary_z_0,
        z_i: &chunk.primary_z_i,
        relaxed: &chunk.secondary_relaxed_instance,
        limb_width: pp.secondary.params().limb_width(),
        limbs_count: pp.secondary.params().limbs_count(),
    }
    .generate_with_inspect::<C2::Scalar>(|buf| {
        debug!("primary X0 verify at {}-step: {buf:?}", chunk.num_steps)
    });

    let primary_x0_actual = get_consistency_marker_input(&chunk.dangling_secondary_instance);
    if primary_x0_expected != primary_x0_actual {
        errors.push(VerificationError::InstanceNotMatch {
            index: 0,
            is_primary: true,
        });
    }

    let secondary_x1_expected = ConsistencyMarkerComputation::<
        '_,
        A2,
        C1,
        RP2::OffCircuit,
        { CONSISTENCY_MARKERS_COUNT },
    > {
        random_oracle_constant: pp.secondary.params().ro_constant().clone(),
        public_params_hash: &pp.digest_1(),
        step: chunk.num_steps,
        z_0: &chunk.secondary_z_0,
        z_i: &chunk.secondary_z_i,
        relaxed: &chunk.primary_relaxed_instance,
        limb_width: pp.primary.params().limb_width(),
        limbs_count: pp.primary.params().limbs_count(),
    }
    .generate_with_inspect::<C1::Scalar>(|buf| {
        debug!("secondary X1 verify at {}-step: {buf:?}", chunk.num_steps)
    });

    let secondary_x1_actual = get_consistency_marker_output(&chunk.dangling_secondary_instance);
    if secondary_x1_expected != secondary_x1_actual {
        errors.push(VerificationError::InstanceNotMatch {
            index: 1,
            is_primary: false,
        });
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
