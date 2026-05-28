use halo2_proofs::{
    circuit::Value,
    plonk::{Advice, Column, Fixed},
    poly::Rotation,
};
use sirius::{
    cyclefold_prelude::bn256::Bn256Cycle,
    fft::CurveAffine,
    halo2curves::{bn256, grumpkin},
    ivc::{
        sangria::{
            batched::{
                produce_batched_proof_artifact, verify_batched_ivc_externally,
                BatchedIvcProofArtifact,
            },
            incrementally_verifiable_computation::{
                verify_ivc_externally_batched, IvcProofArtifact,
            },
        },
        step_circuit::{trivial, AssignedCell, ConstraintSystem, Layouter},
        SangriaIVC, StepCircuit, SynthesisError,
    },
    sangria_prelude::{
        bn256::{new_default_pp, C1Affine, C1Scalar, C2Affine, C2Scalar},
        CommitmentKey, PrimeField,
    },
};
use std::{
    array,
    fs::File,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    time::Instant,
};

const ARITY: usize = 2;
const TABLE_SIZE: usize = 17;
const COMMITMENT_KEY_SIZE: usize = 21;

/// Number of chunks. Must be a power of 2 for the batched IPA primitive.
const NUM_CHUNKS: usize = 2;

const INDIVIDUAL_ARTIFACT_PREFIX: &str = "artifact_chunk_";
const BATCHED_ARTIFACT_PATH: &str = "artifact_batched.data";

// =====================================================================
// Step circuit (same as before)
// =====================================================================

#[derive(Debug, Clone)]
struct StandardPlonkConfig {
    a: Column<Advice>,
    b: Column<Advice>,
    c: Column<Advice>,
    q_l: Column<Fixed>,
    q_r: Column<Fixed>,
    q_o: Column<Fixed>,
    q_m: Column<Fixed>,
    q_c: Column<Fixed>,
}

struct MyStepCircuit<F: PrimeField> {
    pub private_inputs: [F; 2],
}

impl<const A: usize, F: PrimeField> StepCircuit<A, F> for MyStepCircuit<F> {
    type Config = StandardPlonkConfig;

    fn configure(cs: &mut ConstraintSystem<F>) -> Self::Config {
        let [a, b, c] = array::from_fn(|_| cs.advice_column());
        let [q_l, q_r, q_o, q_m, q_c] = array::from_fn(|_| cs.fixed_column());

        [a, b, c].iter().for_each(|col| cs.enable_equality(*col));

        cs.create_gate("universal gate", |vc| {
            let a = vc.query_advice(a, Rotation::cur());
            let b = vc.query_advice(b, Rotation::cur());
            let c = vc.query_advice(c, Rotation::cur());
            let ql = vc.query_fixed(q_l, Rotation::cur());
            let qr = vc.query_fixed(q_r, Rotation::cur());
            let qo = vc.query_fixed(q_o, Rotation::cur());
            let qm = vc.query_fixed(q_m, Rotation::cur());
            let qc = vc.query_fixed(q_c, Rotation::cur());

            vec![ql * a.clone() + qr * b.clone() + qo * c.clone() + qm * a * b + qc]
        });

        StandardPlonkConfig {
            a,
            b,
            c,
            q_l,
            q_r,
            q_o,
            q_m,
            q_c,
        }
    }

    fn synthesize_step(
        &self,
        config: Self::Config,
        layouter: &mut impl Layouter<F>,
        z_i: &[AssignedCell<F, F>; A],
    ) -> Result<[AssignedCell<F, F>; A], SynthesisError> {
        layouter
            .assign_region(
                || "complex-multi-input-step",
                |mut region| {
                    let mut offset = 0;

                    // Row 0: z0_next = z_i[0] + private_inputs[0]
                    z_i[0].copy_advice(|| "state_0", &mut region, config.a, offset)?;
                    let w0 = Value::known(self.private_inputs[0]);
                    region.assign_advice(|| "private_0", config.b, offset, || w0)?;

                    let val_z0_next = z_i[0].value().cloned() + w0;
                    let z0_next_cell =
                        region.assign_advice(|| "z0_next", config.c, offset, || val_z0_next)?;

                    region.assign_fixed(|| "qL", config.q_l, offset, || Value::known(F::ONE))?;
                    region.assign_fixed(|| "qR", config.q_r, offset, || Value::known(F::ONE))?;
                    region.assign_fixed(|| "qO", config.q_o, offset, || Value::known(-F::ONE))?;
                    region.assign_fixed(|| "qM", config.q_m, offset, || Value::known(F::ZERO))?;
                    region.assign_fixed(|| "qC", config.q_c, offset, || Value::known(F::ZERO))?;

                    offset += 1;

                    // Row 1: z1_next = z_i[1] * private_inputs[1]
                    z_i[1].copy_advice(|| "state_1", &mut region, config.a, offset)?;
                    let w1 = Value::known(self.private_inputs[1]);
                    region.assign_advice(|| "private_1", config.b, offset, || w1)?;

                    let val_z1_next = z_i[1].value().cloned() * w1;
                    let z1_next_cell =
                        region.assign_advice(|| "z1_next", config.c, offset, || val_z1_next)?;

                    region.assign_fixed(|| "qM", config.q_m, offset, || Value::known(F::ONE))?;
                    region.assign_fixed(|| "qO", config.q_o, offset, || Value::known(-F::ONE))?;

                    for q in [&config.q_l, &config.q_r, &config.q_c] {
                        region.assign_fixed(|| "zero", *q, offset, || Value::known(F::ZERO))?;
                    }

                    let mut z_out = z_i.clone();
                    z_out[0] = z0_next_cell;
                    z_out[1] = z1_next_cell;
                    Ok(z_out)
                },
            )
            .map_err(SynthesisError::from)
    }
}

// =====================================================================
// Setup
// =====================================================================

pub fn setup_keys<const COMMITMENT_KEY_SIZE: usize, C1: CurveAffine, C2: CurveAffine>(
) -> io::Result<(CommitmentKey<C1>, CommitmentKey<C2>)> {
    let cache_path = Path::new("srs_cache");
    let primary_key = unsafe {
        CommitmentKey::<C1>::load_or_setup_cache(cache_path, "sangria_bn256", COMMITMENT_KEY_SIZE)?
    };
    let secondary_key = unsafe {
        CommitmentKey::<C2>::load_or_setup_cache(
            cache_path,
            "sangria_grumpkin",
            COMMITMENT_KEY_SIZE,
        )?
    };
    Ok((primary_key, secondary_key))
}

fn individual_artifact_path(chunk_idx: usize) -> PathBuf {
    PathBuf::from(format!("{}{}.data", INDIVIDUAL_ARTIFACT_PREFIX, chunk_idx))
}

// =====================================================================
// Per-chunk inputs (varied to exercise different traces)
// =====================================================================

fn chunk_inputs(chunk_idx: usize) -> Vec<[C1Scalar; 2]> {
    match chunk_idx {
        0 => vec![
            [C1Scalar::from(5), C1Scalar::from(2)],
            [C1Scalar::from(10), C1Scalar::from(3)],
            [C1Scalar::from(1), C1Scalar::from(10)],
        ],
        1 => vec![
            [C1Scalar::from(7), C1Scalar::from(4)],
            [C1Scalar::from(2), C1Scalar::from(5)],
            [C1Scalar::from(8), C1Scalar::from(2)],
            [C1Scalar::from(3), C1Scalar::from(6)],
        ],
        2 => vec![
            [C1Scalar::from(11), C1Scalar::from(2)],
            [C1Scalar::from(4), C1Scalar::from(7)],
        ],
        3 => vec![
            [C1Scalar::from(13), C1Scalar::from(3)],
            [C1Scalar::from(2), C1Scalar::from(8)],
            [C1Scalar::from(6), C1Scalar::from(4)],
        ],
        _ => vec![
            [C1Scalar::from(chunk_idx as u64 + 1), C1Scalar::from(2)],
            [C1Scalar::from(chunk_idx as u64 + 3), C1Scalar::from(3)],
            [C1Scalar::from(chunk_idx as u64 * 2), C1Scalar::from(5)],
        ],
    }
}

fn chunk_z0_primary(chunk_idx: usize) -> [C1Scalar; 2] {
    [
        C1Scalar::from(chunk_idx as u64),
        C1Scalar::from(chunk_idx as u64 + 1),
    ]
}

// =====================================================================
// Main
// =====================================================================

fn main() {
    assert!(
        NUM_CHUNKS.is_power_of_two(),
        "NUM_CHUNKS must be a power of 2 (got {})",
        NUM_CHUNKS
    );

    let sc1_template = MyStepCircuit {
        private_inputs: [C1Scalar::from(0); 2],
    };
    let sc2 = trivial::Circuit::<1, C2Scalar>::default();
    let (pk, sk) = setup_keys::<COMMITMENT_KEY_SIZE, C1Affine, C2Affine>().unwrap();
    let pp = new_default_pp::<ARITY, _, 1, _>(
        TABLE_SIZE as u32,
        pk,
        &sc1_template,
        TABLE_SIZE as u32,
        sk,
        &sc2,
    );

    let (primary_decider_pp, primary_decider_vp) =
        SangriaIVC::<ARITY, 1, Bn256Cycle, _, _>::decider_setup(&pp).unwrap();

    // ----------------------------------------------------------------
    // Step 1: Run all K IVCs (load from cache if present).
    // We need the IVCs themselves (not just artifacts) to produce the
    // batched artifact, which goes through partial provers on each.
    //
    // Strategy:
    //   - If individual artifacts exist on disk: load them (no IVC run).
    //   - Otherwise: run IVCs, save individual artifacts, retain the IVCs
    //     in memory to also produce the batched artifact.
    // ----------------------------------------------------------------

    // We track these as Option to handle the cache-hit path.
    let mut ivcs: Vec<Option<SangriaIVC<ARITY, 1, Bn256Cycle, _, _>>> =
        Vec::with_capacity(NUM_CHUNKS);
    let mut individual_artifacts: Vec<
        IvcProofArtifact<ARITY, 1, bn256::G1Affine, grumpkin::G1Affine>,
    > = Vec::with_capacity(NUM_CHUNKS);

    for chunk_idx in 0..NUM_CHUNKS {
        let path = individual_artifact_path(chunk_idx);

        if path.exists() {
            println!(
                "--- Chunk {}: loading existing individual artifact ---",
                chunk_idx
            );
            let load_start = Instant::now();
            let mut file = File::open(&path).expect("failed to open individual artifact");
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes).expect("failed to read");
            let artifact: IvcProofArtifact<ARITY, 1, bn256::G1Affine, grumpkin::G1Affine> =
                bincode::deserialize(&bytes).expect("failed to deserialize");
            println!("  loaded in {} ms", load_start.elapsed().as_millis());
            individual_artifacts.push(artifact);
            ivcs.push(None); // IVC not in memory; will need to re-run if batched artifact also missing
        } else {
            println!("--- Chunk {}: running new IVC ---", chunk_idx);

            let z0_primary = chunk_z0_primary(chunk_idx);
            let z0_secondary = [C2Scalar::from(0)];
            let inputs = chunk_inputs(chunk_idx);

            let folding_start = Instant::now();
            let mut ivc = SangriaIVC::<ARITY, 1, Bn256Cycle, _, _>::new(
                &pp,
                &sc1_template,
                z0_primary,
                &sc2,
                z0_secondary,
                true,
            )
            .unwrap();

            for (i, val) in inputs.into_iter().enumerate() {
                let step_circuit = MyStepCircuit {
                    private_inputs: val,
                };
                ivc.fold_step(&pp, &step_circuit, &sc2).unwrap();
                println!("  step {} → state {:?}", i + 1, ivc.primary_zi());
            }
            println!("  folding time: {} ms", folding_start.elapsed().as_millis());

            // Produce individual artifact.
            let deciding_start = Instant::now();
            let artifact = ivc
                .produce_proof_artifact(&pp, &primary_decider_pp)
                .unwrap();
            println!(
                "  individual deciding time: {} ms",
                deciding_start.elapsed().as_millis()
            );

            // Sanity check.
            let sat_start = Instant::now();
            ivc.verify(&pp).expect("Sat check failed");
            println!("  sat check time: {} ms", sat_start.elapsed().as_millis());

            // Save individual artifact.
            println!("  writing individual artifact to {}", path.display());
            let bytes = bincode::serialize(&artifact).expect("failed to serialize");
            let mut file = File::create(&path).expect("failed to create file");
            file.write_all(&bytes).expect("failed to write");

            individual_artifacts.push(artifact);
            ivcs.push(Some(ivc));
        }
    }

    // ----------------------------------------------------------------
    // Step 2: Produce or load the batched artifact.
    // ----------------------------------------------------------------
    let batched_path = Path::new(BATCHED_ARTIFACT_PATH);

    let batched_artifact: BatchedIvcProofArtifact<ARITY, 1, bn256::G1Affine, grumpkin::G1Affine> =
        if batched_path.exists() {
            println!("\n--- Loading existing batched artifact ---");
            let load_start = Instant::now();
            let mut file = File::open(batched_path).expect("failed to open batched artifact");
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes).expect("failed to read");
            let artifact: BatchedIvcProofArtifact<ARITY, 1, bn256::G1Affine, grumpkin::G1Affine> =
                bincode::deserialize(&bytes).expect("failed to deserialize batched artifact");
            println!("  loaded in {} ms", load_start.elapsed().as_millis());
            artifact
        } else {
            println!("\n--- Producing batched artifact ---");

            // Need all IVCs in memory. If any were loaded from cache (no IVC),
            // we must re-run them now to produce the batched artifact.
            //
            // This handles the edge case: previous run produced individual
            // artifacts but not batched. We re-run the IVCs (folding only,
            // not deciding) to feed the batched producer.
            let ivcs_for_batched: Vec<SangriaIVC<ARITY, 1, Bn256Cycle, _, _>> = ivcs
                .into_iter()
                .enumerate()
                .map(|(chunk_idx, opt_ivc)| {
                    if let Some(ivc) = opt_ivc {
                        ivc
                    } else {
                        // Re-run folding for this chunk.
                        println!("  re-running IVC for chunk {} (folding only)...", chunk_idx);
                        let z0_primary = chunk_z0_primary(chunk_idx);
                        let z0_secondary = [C2Scalar::from(0)];
                        let inputs = chunk_inputs(chunk_idx);

                        let mut ivc = SangriaIVC::<ARITY, 1, Bn256Cycle, _, _>::new(
                            &pp,
                            &sc1_template,
                            z0_primary,
                            &sc2,
                            z0_secondary,
                            true,
                        )
                        .unwrap();

                        for val in inputs {
                            let step_circuit = MyStepCircuit {
                                private_inputs: val,
                            };
                            ivc.fold_step(&pp, &step_circuit, &sc2).unwrap();
                        }
                        ivc
                    }
                })
                .collect();

            let deciding_start = Instant::now();
            let artifact =
                produce_batched_proof_artifact(&pp, &primary_decider_pp, &ivcs_for_batched)
                    .expect("Failed to produce batched artifact");
            println!(
                "  batched deciding time: {} ms",
                deciding_start.elapsed().as_millis()
            );

            // Save batched artifact.
            println!("  writing batched artifact to {}", batched_path.display());
            let bytes = bincode::serialize(&artifact).expect("failed to serialize batched");
            let mut file = File::create(batched_path).expect("failed to create file");
            file.write_all(&bytes).expect("failed to write");

            artifact
        };

    // ----------------------------------------------------------------
    // Step 3: Report sizes.
    // ----------------------------------------------------------------
    println!("\n=== Artifact size comparison ===");

    let mut total_individual = 0usize;
    for (idx, artifact) in individual_artifacts.iter().enumerate() {
        let (primary, secondary) = artifact.get_sizes();
        let total = primary + secondary;
        println!(
            "  chunk {}: individual = {:.2} KB (primary {:.2}, secondary {:.2})",
            idx,
            total as f64 / 1024.0,
            primary as f64 / 1024.0,
            secondary as f64 / 1024.0,
        );
        total_individual += total;
    }
    println!(
        "  All {} individual artifacts: {:.2} KB total",
        NUM_CHUNKS,
        total_individual as f64 / 1024.0
    );

    let batched_size = batched_artifact.get_total_size();
    println!(
        "  Batched: total {:.2} KB (chunks {:.2}, gates {:.2}, perm IPAs {:.2})",
        batched_artifact.get_total_size() as f64 / 1024.0,
        batched_artifact.get_chunks_size() as f64 / 1024.0,
        batched_artifact.get_batched_gates_size() as f64 / 1024.0,
        batched_artifact.get_batched_perm_ipas_size() as f64 / 1024.0,
    );

    let savings = total_individual as i64 - batched_size as i64;
    if savings > 0 {
        println!(
            "  Batching saved {:.2} KB ({:.1}% smaller)",
            savings as f64 / 1024.0,
            100.0 * savings as f64 / total_individual as f64
        );
    } else {
        println!(
            "  Batching cost {:.2} KB extra ({:.1}% larger)",
            (-savings) as f64 / 1024.0,
            100.0 * (-savings) as f64 / total_individual as f64,
        );
        println!("  (At small K, batched IPA fixed overhead exceeds per-chunk savings.)");
    }

    // ----------------------------------------------------------------
    // Step 4: Verify individual artifacts (one at a time).
    // ----------------------------------------------------------------
    println!(
        "\n=== Independent verification of {} chunks ===",
        NUM_CHUNKS
    );

    let independent_start = Instant::now();
    for (idx, artifact) in individual_artifacts.iter().enumerate() {
        let chunk_start = Instant::now();
        verify_ivc_externally_batched(&pp, &primary_decider_vp, std::slice::from_ref(artifact))
            .expect("Individual verification failed");
        println!("  chunk {}: {} ms", idx, chunk_start.elapsed().as_millis());
    }
    let independent_time = independent_start.elapsed().as_millis();
    println!("  Total: {} ms", independent_time);

    // ----------------------------------------------------------------
    // Step 5: Verify individual artifacts batched together (verifier-side batching).
    // ----------------------------------------------------------------
    println!(
        "\n=== Verifier-batched (one MSM across {} chunks) ===",
        NUM_CHUNKS
    );

    let verifier_batched_start = Instant::now();
    verify_ivc_externally_batched(&pp, &primary_decider_vp, &individual_artifacts)
        .expect("Verifier-batched verification failed");
    let verifier_batched_time = verifier_batched_start.elapsed().as_millis();
    println!("  Total: {} ms", verifier_batched_time);

    // ----------------------------------------------------------------
    // Step 6: Verify the prover-batched artifact.
    // ----------------------------------------------------------------
    println!(
        "\n=== Prover-batched verification ({} chunks in one artifact) ===",
        NUM_CHUNKS
    );

    let prover_batched_start = Instant::now();
    verify_batched_ivc_externally(&pp, &primary_decider_vp, &batched_artifact)
        .expect("Prover-batched verification failed");
    let prover_batched_time = prover_batched_start.elapsed().as_millis();
    println!("  Total: {} ms", prover_batched_time);

    // ----------------------------------------------------------------
    // Summary.
    // ----------------------------------------------------------------
    println!("\n=== Summary ===");
    println!("  Independent verification:     {} ms", independent_time);
    println!(
        "  Verifier-batched (Phase 2):   {} ms",
        verifier_batched_time
    );
    println!("  Prover-batched (Phase 3):     {} ms", prover_batched_time);
    println!();
    println!(
        "  Individual artifacts: {:.2} KB total",
        total_individual as f64 / 1024.0
    );
    println!(
        "  Prover-batched artifact: {:.2} KB",
        batched_size as f64 / 1024.0
    );

    println!("\nAll verifications successful!");
}
