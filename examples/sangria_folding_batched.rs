// examples/sangria_folding_batched.rs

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
        sangria::incrementally_verifiable_computation::{
            verify_ivc_externally_batched, IvcProofArtifact,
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

// Same circuit as the original example.
const ARITY: usize = 2;
const TABLE_SIZE: usize = 17;
const COMMITMENT_KEY_SIZE: usize = 21;

/// Number of artifacts to produce and verify in a batch.
const NUM_CHUNKS: usize = 3;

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

/// Generate an artifact path for a given chunk index.
fn artifact_path(chunk_idx: usize) -> PathBuf {
    PathBuf::from(format!("artifact_chunk_{}.data", chunk_idx))
}

/// Inputs for each chunk. Each chunk runs its own IVC with these inputs.
///
/// We vary the inputs across chunks so each chunk's IVC takes a different
/// path through the state space — this exercises the cross-chunk batching
/// on genuinely different proofs rather than identical ones.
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
        _ => vec![
            [C1Scalar::from(chunk_idx as u64 + 1), C1Scalar::from(2)],
            [C1Scalar::from(chunk_idx as u64 + 3), C1Scalar::from(3)],
            [C1Scalar::from(chunk_idx as u64 * 2), C1Scalar::from(5)],
        ],
    }
}

/// Different initial primary state per chunk so the traces diverge from step 0.
fn chunk_z0_primary(chunk_idx: usize) -> [C1Scalar; 2] {
    [
        C1Scalar::from(chunk_idx as u64),
        C1Scalar::from(chunk_idx as u64 + 1),
    ]
}

fn main() {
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
    // Produce or load NUM_CHUNKS artifacts.
    // ----------------------------------------------------------------
    let mut artifacts: Vec<IvcProofArtifact<ARITY, 1, bn256::G1Affine, grumpkin::G1Affine>> =
        Vec::with_capacity(NUM_CHUNKS);

    for chunk_idx in 0..NUM_CHUNKS {
        let path = artifact_path(chunk_idx);

        let artifact = if path.exists() {
            println!("--- Chunk {}: loading existing artifact ---", chunk_idx);

            let load_start = Instant::now();
            let mut file = File::open(&path).expect("failed to open artifact");
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes).expect("failed to read artifact");
            let artifact: IvcProofArtifact<ARITY, 1, bn256::G1Affine, grumpkin::G1Affine> =
                bincode::deserialize(&bytes).expect("failed to deserialize artifact");
            println!(
                "  loaded in {} ms",
                load_start.elapsed().as_millis()
            );
            artifact
        } else {
            println!("--- Chunk {}: generating new artifact ---", chunk_idx);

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
                println!(
                    "  step {} → state {:?}",
                    i + 1,
                    ivc.primary_zi()
                );
            }
            println!(
                "  folding time: {} ms",
                folding_start.elapsed().as_millis()
            );

            let deciding_start = Instant::now();
            let artifact = ivc
                .produce_proof_artifact(&pp, &primary_decider_pp)
                .unwrap();
            println!(
                "  deciding time: {} ms",
                deciding_start.elapsed().as_millis()
            );

            let sat_start = Instant::now();
            ivc.verify(&pp).expect("Verification failed");
            println!(
                "  sat check time: {} ms",
                sat_start.elapsed().as_millis()
            );

            println!("  writing artifact to {}", path.display());
            let serialized =
                bincode::serialize(&artifact).expect("failed to serialize artifact");
            let mut file = File::create(&path).expect("failed to create artifact file");
            file.write_all(&serialized).expect("failed to write artifact");

            artifact
        };

        artifacts.push(artifact);
    }

    // ----------------------------------------------------------------
    // Report sizes.
    // ----------------------------------------------------------------
    let mut total_primary = 0usize;
    let mut total_secondary = 0usize;
    for (idx, artifact) in artifacts.iter().enumerate() {
        let (primary, secondary) = artifact.get_sizes();
        println!(
            "Chunk {}: primary {:.2} kb, secondary {:.2} kb, total {:.2} kb",
            idx,
            primary as f64 / 1024.0,
            secondary as f64 / 1024.0,
            (primary + secondary) as f64 / 1024.0,
        );
        total_primary += primary;
        total_secondary += secondary;
    }
    println!(
        "All {} chunks: primary {:.2} kb, secondary {:.2} kb, total {:.2} kb",
        NUM_CHUNKS,
        total_primary as f64 / 1024.0,
        total_secondary as f64 / 1024.0,
        (total_primary + total_secondary) as f64 / 1024.0,
    );

    // ----------------------------------------------------------------
    // Batched verification: ONE call covers all chunks.
    // ----------------------------------------------------------------
    println!("\n=== Batched verification of {} chunks ===", NUM_CHUNKS);

    let batched_start = Instant::now();
    verify_ivc_externally_batched(&pp, &primary_decider_vp, &artifacts)
        .expect("Batched verification failed");
    let batched_time = batched_start.elapsed().as_millis();
    println!("Batched verifying time: {} ms", batched_time);

    // ----------------------------------------------------------------
    // For comparison: verify each chunk independently and sum the times.
    // ----------------------------------------------------------------
    println!("\n=== Independent verification of {} chunks ===", NUM_CHUNKS);

    let independent_start = Instant::now();
    for (idx, artifact) in artifacts.iter().enumerate() {
        let chunk_start = Instant::now();
        verify_ivc_externally_batched(
            &pp,
            &primary_decider_vp,
            std::slice::from_ref(artifact),
        )
        .expect("Independent verification failed");
        println!(
            "  chunk {}: {} ms",
            idx,
            chunk_start.elapsed().as_millis()
        );
    }
    let independent_time = independent_start.elapsed().as_millis();
    println!("Independent verifying time: {} ms", independent_time);

    println!("\n=== Summary ===");
    println!("Batched:     {} ms", batched_time);
    println!("Independent: {} ms", independent_time);
    if batched_time < independent_time {
        println!(
            "Batching saved {} ms ({:.1}% faster)",
            independent_time - batched_time,
            100.0 * (independent_time - batched_time) as f64 / independent_time as f64
        );
    }

    println!("\nAll verifications successful!");
}