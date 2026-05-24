use halo2_proofs::{
    circuit::Value,
    plonk::{Advice, Column, Fixed},
    poly::Rotation,
};
use sirius::{
    cyclefold_prelude::bn256::Bn256Cycle, fft::CurveAffine, halo2curves::{bn256, grumpkin}, ivc::{
        SangriaIVC, StepCircuit, SynthesisError, sangria::incrementally_verifiable_computation::{IvcProofArtifact, verify_ivc_externally_deferred}, step_circuit::{AssignedCell, ConstraintSystem, Layouter, trivial}
    }, sangria_prelude::{
        CommitmentKey, PrimeField, bn256::{C1Affine, C1Scalar, C2Affine, C2Scalar, new_default_pp}
    }
};
use std::{array, fs::File, io::{self, Read, Write}, path::Path, time::Instant};

// ARITY is now 2: We pass two values (e.g., a 'sum' and a 'product') across steps.
const ARITY: usize = 2;
const TABLE_SIZE: usize = 17;
const COMMITMENT_KEY_SIZE: usize = 21;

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

/// Now holds multiple private inputs unique to this specific step.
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

                    // --- Row 0: State[0] update ---
                    // Logic: z0_next = z_i[0] + private_inputs[0]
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

                    // --- Row 1: State[1] update ---
                    // Logic: z1_next = z_i[1] * private_inputs[1]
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

    // 1. Setup Primary Key (BN256)
    let primary_key = unsafe {
        CommitmentKey::<C1>::load_or_setup_cache(cache_path, "sangria_bn256", COMMITMENT_KEY_SIZE)?
    };

    // 2. Setup Secondary Key (Grumpkin)
    let secondary_key = unsafe {
        CommitmentKey::<C2>::load_or_setup_cache(
            cache_path,
            "sangria_grumpkin",
            COMMITMENT_KEY_SIZE,
        )?
    };
    Ok((primary_key, secondary_key))
}

fn main() {
    const ARTIFACT_PATH: &str = "artifact.data";

    let sc1_template = MyStepCircuit {
        private_inputs: [C1Scalar::from(0); 2],
    };
    let sc2 = trivial::Circuit::<1, C2Scalar>::default();
    let (pk, sk) =
        setup_keys::<COMMITMENT_KEY_SIZE, C1Affine, C2Affine>()
            .unwrap();
    let pp = new_default_pp::<ARITY, _, 1, _>(
        TABLE_SIZE as u32,
        pk,
        &sc1_template,
        TABLE_SIZE as u32,
        sk,
        &sc2,
    );

    let (primary_decider_pp, primary_decider_vp) =
        SangriaIVC::<ARITY, 1, Bn256Cycle, _, _>::decider_setup(&pp)
            .unwrap();

    // Try loading existing artifact first
    let artifact = if Path::new(ARTIFACT_PATH).exists() {
        println!("Found existing artifact, loading...");

        let load_start = Instant::now();
        let mut file = File::open(ARTIFACT_PATH)
            .expect("failed to open artifact.data");
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)
            .expect("failed to read artifact.data");
        let artifact: IvcProofArtifact<ARITY, 1, bn256::G1Affine, grumpkin::G1Affine> =
            bincode::deserialize(&bytes)
                .expect("failed to deserialize artifact");
        println!(
            "Artifact loaded in {} ms",
            load_start.elapsed().as_millis()
        );
        artifact
    } else {
        println!("No artifact found. Generating new one...");

        // Initial state
        let z0_primary = [C1Scalar::from(0), C1Scalar::from(1)];
        let z0_secondary = [C2Scalar::from(0)];
        let inputs = vec![
            [C1Scalar::from(5), C1Scalar::from(2)],
            [C1Scalar::from(10), C1Scalar::from(3)],
            [C1Scalar::from(1), C1Scalar::from(10)],
        ];
        let folding_start = Instant::now();
        let mut ivc =
            SangriaIVC::<ARITY, 1, Bn256Cycle, _, _>::new(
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
            ivc.fold_step(&pp, &step_circuit, &sc2)
                .unwrap();
            println!(
                "Step {} output state: {:?}",
                i + 1,
                ivc.primary_zi()
            );
        }
        println!(
            "Total folding time: {} ms",
            folding_start.elapsed().as_millis()
        );

        let deciding_start = Instant::now();
        let artifact = ivc
            .produce_proof_artifact(&pp, &primary_decider_pp)
            .unwrap();
        println!(
            "Deciding time: {} ms",
            deciding_start.elapsed().as_millis()
        );

        // Verbose checker
        let sat_start = std::time::Instant::now();
        ivc.verify(&pp).expect("Verification failed");
        let sat_elapsed = sat_start.elapsed();
        println!("Satisfiability check time: {} ms", sat_elapsed.as_millis());

        // Serialize artifact
        println!("Writing artifact to disk...");
        let serialized =
            bincode::serialize(&artifact)
                .expect("failed to serialize artifact");
        let mut file = File::create(ARTIFACT_PATH)
            .expect("failed to create artifact.data");
        file.write_all(&serialized)
            .expect("failed to write artifact.data");
        println!("Artifact written to {}", ARTIFACT_PATH);

        artifact
    };

    let (primary_size, secondary_size) = artifact.get_sizes();
    println!(
        "Primary size: {:<.2} kb\n\
         Secondary size: {:<.2} kb\n\
         Total size: {:<.2} kb",
        primary_size as f64 / 1024.0,
        secondary_size as f64 / 1024.0,
        (primary_size + secondary_size) as f64 / 1024.0,
    );

    // Succint verification
    let verifying_start = Instant::now();
    verify_ivc_externally_deferred(
        &pp,
        &primary_decider_vp,
        &artifact,
    )
    .expect("Verification failed");
    println!(
        "Deferred verifying time: {} ms",
        verifying_start.elapsed().as_millis()
    );
    println!("External verification successful!");
}