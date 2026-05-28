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
    arithmetic::CurveAffine,
    halo2curves::{ff::PrimeFieldBits, group::prime::PrimeCurveAffine},
};
use serde::{Deserialize, Serialize};
use tracing::{debug, info_span, instrument};

use crate::{
    ff::{FromUniformBytes, WithSmallOrderMulGroup}, ivc::{Instances, SangriaIVC, StepCircuit, sangria::{PublicParams, consistency_markers_computation::ConsistencyMarkerComputation, incrementally_verifiable_computation::{IvcCurveCycle, get_consistency_marker_input, get_consistency_marker_output}}}, main_gate::MainGateConfig, nifs::{
        self,
        sangria::{
            CONSISTENCY_MARKERS_COUNT, Error, GateDeciderProof, GateDeciderProverParam, GateDeciderVerifierParam, GetConsistencyMarkers, VanillaFS, accumulator::{FoldablePlonkInstance, RelaxedPlonkInstance, RelaxedPlonkTrace}, batched_ipa::{
                BatchedIpaInputs, BatchedIpaProof, BatchedIpaVerifyInputs, ChunkIpaSlot, ChunkIpaVerifyInput, batched_ipa_prove, batched_ipa_verify
            }, ipa::IpaParams, secondary_decider::{
                build_gate_identity_params,
                gate::{
                    GateIpaSlotData, GatePartialProof, prove_secondary_gate_identity_partial, verify_secondary_gate_identity_partial
                },
                permutation::{
                    PermIpaSlotData, PermPartialProof, prove_secondary_permutation_partial, verify_secondary_permutation_partial
                },
            }
        },
    }, poseidon::{ROPair, ROTrait},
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
    // Primary side (per-chunk, not batched).
    pub primary_relaxed_instance:
        nifs::sangria::accumulator::RelaxedPlonkInstance<C1, { CONSISTENCY_MARKERS_COUNT }>,
    pub primary_decider_proof: GateDeciderProof<C1>,
    pub primary_pub_instances: Vec<Instances<C1::Scalar>>,
    #[serde(with = "serde_arrays")]
    pub primary_z_0: [C1::Scalar; A1],
    #[serde(with = "serde_arrays")]
    pub primary_z_i: [C1::Scalar; A1],

    // Secondary instance/markers.
    pub secondary_relaxed_instance:
        nifs::sangria::accumulator::RelaxedPlonkInstance<C2, { CONSISTENCY_MARKERS_COUNT }>,
    pub secondary_pub_instances: Vec<Instances<C2::Scalar>>,
    #[serde(with = "serde_arrays")]
    pub secondary_z_0: [C2::Scalar; A2],
    #[serde(with = "serde_arrays")]
    pub secondary_z_i: [C2::Scalar; A2],
    pub dangling_secondary_instance: FoldablePlonkInstance<C2, { CONSISTENCY_MARKERS_COUNT }>,
    pub num_steps: usize,

    // Per-chunk partial proofs (sumcheck + commits + claimed evals).
    pub secondary_acc_gate_partial: GatePartialProof<C2>,
    pub secondary_acc_perm_partial: PermPartialProof<C2>,
    pub secondary_dangling_gate_partial: GatePartialProof<C2>,
    pub secondary_dangling_perm_partial: PermPartialProof<C2>,
}

/// The 22 batched IPAs covering all K chunks' secondary IPA openings.
#[derive(Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedIpas<C: CurveAffine> {
    // Accumulator side.
    pub acc_gate_columns: Vec<BatchedIpaProof<C>>,
    pub acc_gate_e: BatchedIpaProof<C>,
    pub acc_perm_z_triple: BatchedIpaProof<C>,
    pub acc_perm_cross: BatchedIpaProof<C>,

    // Dangling side.
    pub dangling_gate_columns: Vec<BatchedIpaProof<C>>,
    pub dangling_gate_e: BatchedIpaProof<C>,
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
    pub batched_ipas: BatchedIpas<C2>,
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
        bincode::serialized_size(&self).unwrap() as usize
    }

    pub fn get_chunks_size(&self) -> usize {
        bincode::serialized_size(&self.chunks).unwrap() as usize
    }

    pub fn get_batched_ipas_size(&self) -> usize {
        bincode::serialized_size(&self.batched_ipas).unwrap() as usize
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
    ivcs: &[SangriaIVC<A1, A2, Cycle, SC1, SC2>],
) -> Result<BatchedIvcProofArtifact<A1, A2, Cycle::C1, Cycle::C2>, Error>
where
    Cycle: IvcCurveCycle,
    SC1: StepCircuit<A1, <Cycle::C1 as PrimeCurveAffine>::Scalar>,
    SC2: StepCircuit<A2, <Cycle::C2 as PrimeCurveAffine>::Scalar>,
    RP1: ROPair<<Cycle::C1 as PrimeCurveAffine>::Scalar, Config = MainGateConfig<T>>,
    RP2: ROPair<<Cycle::C2 as PrimeCurveAffine>::Scalar, Config = MainGateConfig<T>>,
{
    let k_chunks = ivcs.len();
    assert!(
        k_chunks.is_power_of_two(),
        "K must be a power of 2 (got {}). Pad with trivial chunks if needed.",
        k_chunks
    );
    assert!(k_chunks > 0, "Need at least one chunk");

    // ----------------------------------------------------------------
    // Setup: shared parameters across all chunks.
    // ----------------------------------------------------------------
    let secondary_ipa_params = IpaParams::from_ck(pp.secondary.arc_ck());
    let k_secondary = pp.secondary.k_table_size() as usize;
    let n_secondary = 1usize << k_secondary;

    let gate_params = build_gate_identity_params(pp.secondary.S(), k_secondary);
    let perm_data = &pp.secondary.S().permutation_data;
    let perm_params = crate::nifs::sangria::secondary_decider::gate::build_secondary_perm_params(
        pp.secondary.S(),
        &perm_data,
        k_secondary,
    );

    let z_len = 1usize << perm_params.k_z;
    let n_w = 1usize << perm_params.k_w;

    // ----------------------------------------------------------------
    // Phase 1: Run partial provers for each chunk, gather data.
    // ----------------------------------------------------------------
    let _s = info_span!("phase_1_partial_proofs").entered();

    let mut chunks: Vec<ChunkPublicData<A1, A2, Cycle::C1, Cycle::C2>> =
        Vec::with_capacity(k_chunks);
    let mut per_chunk_slots: Vec<PerChunkSlots<Cycle::C2>> = Vec::with_capacity(k_chunks);

    for (chunk_idx, ivc) in ivcs.iter().enumerate() {
        let _s = info_span!("chunk", chunk_idx).entered();

        // ------- Primary decider (per-chunk) -------
        let primary_decider_proof = {
            let _s = info_span!("primary_decider").entered();
            let mut transcript = RP2::OffCircuit::new(pp.secondary.params().ro_constant().clone());
            VanillaFS::<Cycle::C1, { CONSISTENCY_MARKERS_COUNT }>::prove_decider(
                primary_decider_pp,
                &ivc.primary_layout,
                &ivc.primary.relaxed_trace,
                &mut transcript,
            )?
        };

        // ------- Secondary accumulator: gate + perm partial -------
        let acc_relaxed = &ivc.secondary.relaxed_trace;

        let (acc_gate_partial, acc_gate_ipa) = {
            let _s = info_span!("acc_gate_partial").entered();
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            prove_secondary_gate_identity_partial::<Cycle::C2>(
                &gate_params,
                acc_relaxed,
                pp.secondary.S(),
                &secondary_ipa_params,
                &mut transcript,
            )
        };

        let (acc_perm_partial, acc_perm_ipa) = {
            let _s = info_span!("acc_perm_partial").entered();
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

        // ------- Secondary dangling: gate + perm partial -------
        let dangling_as_relaxed =
            RelaxedPlonkTrace::from_regular(ivc.secondary_trace[0].clone(), k_secondary);

        let (dangling_gate_partial, dangling_gate_ipa) = {
            let _s = info_span!("dangling_gate_partial").entered();
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            prove_secondary_gate_identity_partial::<Cycle::C2>(
                &gate_params,
                &dangling_as_relaxed,
                pp.secondary.S(),
                &secondary_ipa_params,
                &mut transcript,
            )
        };

        let (dangling_perm_partial, dangling_perm_ipa) = {
            let _s = info_span!("dangling_perm_partial").entered();
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            let markers = GetConsistencyMarkers::<
                { CONSISTENCY_MARKERS_COUNT },
                _,
            >::get_consistency_markers(&ivc.secondary_trace[0].u);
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

        chunks.push(ChunkPublicData {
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

            secondary_acc_gate_partial: acc_gate_partial,
            secondary_acc_perm_partial: acc_perm_partial,
            secondary_dangling_gate_partial: dangling_gate_partial,
            secondary_dangling_perm_partial: dangling_perm_partial,
        });

        per_chunk_slots.push(PerChunkSlots {
            acc_gate: acc_gate_ipa,
            acc_perm: acc_perm_ipa,
            dangling_gate: dangling_gate_ipa,
            dangling_perm: dangling_perm_ipa,
        });
    }

    drop(_s);

    // ----------------------------------------------------------------
    // Phase 2: Run batched IPAs for each slot.
    // ----------------------------------------------------------------
    let _s = info_span!("phase_2_batched_ipas").entered();

    let num_advice = gate_params.num_witness_cols;

    // Helper closure to run one slot.
    let run_slot = |slot_data: Vec<ChunkIpaSlot<Cycle::C2>>,
                    generators: &[Cycle::C2],
                    label: &[u8]|
     -> BatchedIpaProof<Cycle::C2> {
        let inputs = BatchedIpaInputs {
            generators,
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

    // ------- Accumulator side -------
    let acc_gate_columns: Vec<BatchedIpaProof<Cycle::C2>> = (0..num_advice)
        .map(|col_idx| {
            let slot_data: Vec<_> = per_chunk_slots
                .iter()
                .map(|s| s.acc_gate.columns[col_idx].clone())
                .collect();
            let gens = &secondary_ipa_params.ck[col_idx * n_secondary..(col_idx + 1) * n_secondary];
            let label = format!("acc_gate_col_{}", col_idx);
            run_slot(slot_data, gens, label.as_bytes())
        })
        .collect();

    let acc_gate_e = {
        let slot_data: Vec<_> = per_chunk_slots.iter().map(|s| s.acc_gate.e.clone()).collect();
        run_slot(slot_data, &secondary_ipa_params.ck[..n_secondary], b"acc_gate_e")
    };

    let acc_perm_z_triple = {
        let slot_data: Vec<_> = per_chunk_slots
            .iter()
            .map(|s| s.acc_perm.z_triple.clone())
            .collect();
        run_slot(slot_data, &secondary_ipa_params.ck[..z_len], b"acc_perm_z_triple")
    };

    let acc_perm_cross = {
        let slot_data: Vec<_> = per_chunk_slots
            .iter()
            .map(|s| s.acc_perm.cross.clone())
            .collect();
        run_slot(slot_data, &secondary_ipa_params.ck[..n_w], b"acc_perm_cross")
    };

    // ------- Dangling side -------
    let dangling_gate_columns: Vec<BatchedIpaProof<Cycle::C2>> = (0..num_advice)
        .map(|col_idx| {
            let slot_data: Vec<_> = per_chunk_slots
                .iter()
                .map(|s| s.dangling_gate.columns[col_idx].clone())
                .collect();
            let gens = &secondary_ipa_params.ck[col_idx * n_secondary..(col_idx + 1) * n_secondary];
            let label = format!("dangling_gate_col_{}", col_idx);
            run_slot(slot_data, gens, label.as_bytes())
        })
        .collect();

    let dangling_gate_e = {
        let slot_data: Vec<_> = per_chunk_slots
            .iter()
            .map(|s| s.dangling_gate.e.clone())
            .collect();
        run_slot(slot_data, &secondary_ipa_params.ck[..n_secondary], b"dangling_gate_e")
    };

    let dangling_perm_z_triple = {
        let slot_data: Vec<_> = per_chunk_slots
            .iter()
            .map(|s| s.dangling_perm.z_triple.clone())
            .collect();
        run_slot(slot_data, &secondary_ipa_params.ck[..z_len], b"dangling_perm_z_triple")
    };

    let dangling_perm_cross = {
        let slot_data: Vec<_> = per_chunk_slots
            .iter()
            .map(|s| s.dangling_perm.cross.clone())
            .collect();
        run_slot(slot_data, &secondary_ipa_params.ck[..n_w], b"dangling_perm_cross")
    };

    drop(_s);

    Ok(BatchedIvcProofArtifact {
        chunks,
        batched_ipas: BatchedIpas {
            acc_gate_columns,
            acc_gate_e,
            acc_perm_z_triple,
            acc_perm_cross,
            dangling_gate_columns,
            dangling_gate_e,
            dangling_perm_z_triple,
            dangling_perm_cross,
        },
    })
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
) -> Result<(), crate::ivc::sangria::incrementally_verifiable_computation::Error>
where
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
    use crate::ivc::sangria::incrementally_verifiable_computation::{Error, VerificationError};

    let k_chunks = artifact.chunks.len();
    if !k_chunks.is_power_of_two() {
        return Err(Error::VerifyFailed(vec![]));
    }

    let mut errors = vec![];

    // ----------------------------------------------------------------
    // Setup shared params (mirror prover).
    // ----------------------------------------------------------------
    let secondary_ipa_params = IpaParams::from_ck(pp.secondary.arc_ck());
    let k_secondary = pp.secondary.k_table_size() as usize;
    let n_secondary = 1usize << k_secondary;

    let gate_params = build_gate_identity_params(pp.secondary.S(), k_secondary);
    let perm_data = &pp.secondary.S().permutation_data;
    let perm_params = crate::nifs::sangria::secondary_decider::gate::build_secondary_perm_params(
        pp.secondary.S(),
        &perm_data,
        k_secondary,
    );

    let z_len = 1usize << perm_params.k_z;
    let n_w = 1usize << perm_params.k_w;
    let num_advice = gate_params.num_witness_cols;

    // ----------------------------------------------------------------
    // Phase 1: Per-chunk verification (primary decider + sumcheck verify +
    // consistency markers). Collect IPA verify inputs.
    // ----------------------------------------------------------------
    let _s = info_span!("phase_1_per_chunk_verify").entered();

    let mut acc_gate_column_inputs: Vec<Vec<ChunkIpaVerifyInput<C2>>> =
        vec![Vec::with_capacity(k_chunks); num_advice];
    let mut acc_gate_e_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);
    let mut acc_perm_z_triple_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);
    let mut acc_perm_cross_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);
    let mut dangling_gate_column_inputs: Vec<Vec<ChunkIpaVerifyInput<C2>>> =
        vec![Vec::with_capacity(k_chunks); num_advice];
    let mut dangling_gate_e_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);
    let mut dangling_perm_z_triple_inputs: Vec<ChunkIpaVerifyInput<C2>> =
        Vec::with_capacity(k_chunks);
    let mut dangling_perm_cross_inputs: Vec<ChunkIpaVerifyInput<C2>> = Vec::with_capacity(k_chunks);

    for (chunk_idx, chunk) in artifact.chunks.iter().enumerate() {
        let _s = info_span!("chunk", chunk_idx).entered();

        // ------- Primary decider -------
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

        // ------- Accumulator gate partial verify -------
        match {
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            verify_secondary_gate_identity_partial::<C2>(
                &gate_params,
                &chunk.secondary_relaxed_instance,
                pp.secondary.S(),
                &chunk.secondary_acc_gate_partial,
                &mut transcript,
            )
        } {
            Ok(verify_data) => {
                for (col_idx, input) in verify_data.columns.into_iter().enumerate() {
                    acc_gate_column_inputs[col_idx].push(input);
                }
                acc_gate_e_inputs.push(verify_data.e);
            }
            Err(err) => {
                errors.push(VerificationError::NotSat {
                    err,
                    is_primary: false,
                    is_relaxed: true,
                });
            }
        }

        // ------- Accumulator perm partial verify -------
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
            Ok(verify_data) => {
                acc_perm_z_triple_inputs.push(verify_data.z_triple);
                acc_perm_cross_inputs.push(verify_data.cross);
            }
            Err(err) => {
                errors.push(VerificationError::NotSat {
                    err,
                    is_primary: false,
                    is_relaxed: true,
                });
            }
        }

        // ------- Dangling gate partial verify -------
        let dangling_U = RelaxedPlonkInstance::<C2, { CONSISTENCY_MARKERS_COUNT }>::from(
            chunk.dangling_secondary_instance.clone(),
        );

        match {
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            verify_secondary_gate_identity_partial::<C2>(
                &gate_params,
                &dangling_U,
                pp.secondary.S(),
                &chunk.secondary_dangling_gate_partial,
                &mut transcript,
            )
        } {
            Ok(verify_data) => {
                for (col_idx, input) in verify_data.columns.into_iter().enumerate() {
                    dangling_gate_column_inputs[col_idx].push(input);
                }
                dangling_gate_e_inputs.push(verify_data.e);
            }
            Err(err) => {
                errors.push(VerificationError::NotSat {
                    err,
                    is_primary: false,
                    is_relaxed: false,
                });
            }
        }

        // ------- Dangling perm partial verify -------
        match {
            let mut transcript = RP1::OffCircuit::new(pp.primary.params().ro_constant().clone());
            let markers = GetConsistencyMarkers::<
                { CONSISTENCY_MARKERS_COUNT },
                _,
            >::get_consistency_markers(&chunk.dangling_secondary_instance);
            verify_secondary_permutation_partial::<C2>(
                &perm_params,
                &markers.to_vec(),
                &chunk.dangling_secondary_instance.W_commitments[0],
                &secondary_ipa_params,
                &chunk.secondary_dangling_perm_partial,
                &mut transcript,
            )
        } {
            Ok(verify_data) => {
                dangling_perm_z_triple_inputs.push(verify_data.z_triple);
                dangling_perm_cross_inputs.push(verify_data.cross);
            }
            Err(err) => {
                errors.push(VerificationError::NotSat {
                    err,
                    is_primary: false,
                    is_relaxed: false,
                });
            }
        }

        // ------- Consistency markers -------
        if let Err(marker_errs) = verify_chunk_consistency_markers::<A1, A2, T, _, _, _, _, _, _>(pp, chunk) {
            errors.extend(marker_errs);
        }
    }

    drop(_s);

    // Short-circuit on per-chunk failures: don't bother with IPA batches if
    // any sumcheck or marker check failed.
    if !errors.is_empty() {
        return Err(Error::VerifyFailed(errors));
    }

    // ----------------------------------------------------------------
    // Phase 2: Verify each batched IPA.
    // ----------------------------------------------------------------
    let _s = info_span!("phase_2_batched_ipa_verify").entered();

    let verify_slot = |slot_inputs: Vec<ChunkIpaVerifyInput<C2>>,
                       generators: &[C2],
                       proof: &BatchedIpaProof<C2>,
                       label: &[u8]|
     -> Result<(), crate::nifs::sangria::VerifyError> {
        let inputs = BatchedIpaVerifyInputs {
            generators,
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

    // Accumulator side.
    for col_idx in 0..num_advice {
        let gens = &secondary_ipa_params.ck[col_idx * n_secondary..(col_idx + 1) * n_secondary];
        let label = format!("acc_gate_col_{}", col_idx);
        if let Err(err) = verify_slot(
            acc_gate_column_inputs[col_idx].clone(),
            gens,
            &artifact.batched_ipas.acc_gate_columns[col_idx],
            label.as_bytes(),
        ) {
            errors.push(VerificationError::NotSat {
                err,
                is_primary: false,
                is_relaxed: true,
            });
        }
    }

    if let Err(err) = verify_slot(
        acc_gate_e_inputs,
        &secondary_ipa_params.ck[..n_secondary],
        &artifact.batched_ipas.acc_gate_e,
        b"acc_gate_e",
    ) {
        errors.push(VerificationError::NotSat {
            err,
            is_primary: false,
            is_relaxed: true,
        });
    }

    if let Err(err) = verify_slot(
        acc_perm_z_triple_inputs,
        &secondary_ipa_params.ck[..z_len],
        &artifact.batched_ipas.acc_perm_z_triple,
        b"acc_perm_z_triple",
    ) {
        errors.push(VerificationError::NotSat {
            err,
            is_primary: false,
            is_relaxed: true,
        });
    }

    if let Err(err) = verify_slot(
        acc_perm_cross_inputs,
        &secondary_ipa_params.ck[..n_w],
        &artifact.batched_ipas.acc_perm_cross,
        b"acc_perm_cross",
    ) {
        errors.push(VerificationError::NotSat {
            err,
            is_primary: false,
            is_relaxed: true,
        });
    }

    // Dangling side.
    for col_idx in 0..num_advice {
        let gens = &secondary_ipa_params.ck[col_idx * n_secondary..(col_idx + 1) * n_secondary];
        let label = format!("dangling_gate_col_{}", col_idx);
        if let Err(err) = verify_slot(
            dangling_gate_column_inputs[col_idx].clone(),
            gens,
            &artifact.batched_ipas.dangling_gate_columns[col_idx],
            label.as_bytes(),
        ) {
            errors.push(VerificationError::NotSat {
                err,
                is_primary: false,
                is_relaxed: false,
            });
        }
    }

    if let Err(err) = verify_slot(
        dangling_gate_e_inputs,
        &secondary_ipa_params.ck[..n_secondary],
        &artifact.batched_ipas.dangling_gate_e,
        b"dangling_gate_e",
    ) {
        errors.push(VerificationError::NotSat {
            err,
            is_primary: false,
            is_relaxed: false,
        });
    }

    if let Err(err) = verify_slot(
        dangling_perm_z_triple_inputs,
        &secondary_ipa_params.ck[..z_len],
        &artifact.batched_ipas.dangling_perm_z_triple,
        b"dangling_perm_z_triple",
    ) {
        errors.push(VerificationError::NotSat {
            err,
            is_primary: false,
            is_relaxed: false,
        });
    }

    if let Err(err) = verify_slot(
        dangling_perm_cross_inputs,
        &secondary_ipa_params.ck[..n_w],
        &artifact.batched_ipas.dangling_perm_cross,
        b"dangling_perm_cross",
    ) {
        errors.push(VerificationError::NotSat {
            err,
            is_primary: false,
            is_relaxed: false,
        });
    }

    drop(_s);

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