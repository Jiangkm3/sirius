//! Nebula-style shared column on the Sangria IVC.
//!
//! Two *different* step circuits place the *same* shared values in their shared column:
//!
//! - `MulCircuit`:    z' = z + s0 * s1
//! - `AffineCircuit`: z' = s0 * z + s1
//!
//! Each chain's secondary circuit hashes every folded primary step's shared-column commitment
//! into `secondary_z[0]` (the chain's incremental commitment, IC). The example checks:
//!
//! 1. both chains end with the same IC (same shared values, same order);
//! 2. changing one shared value changes the IC;
//! 3. every chain passes the native `IVC::verify` and the external decider.
//!
//! Every step runs under `MockProver` (debug mode), so a constraint the off-circuit mirror gets
//! wrong fails at the step where it happens.
//!
//! Run with `cargo run --release --example sangria_shared_column`.

use std::array;

use halo2_proofs::{
    circuit::Value,
    plonk::{Advice, Column, Error, Fixed},
    poly::Rotation,
};
use sirius::{
    cyclefold_prelude::bn256::Bn256Cycle,
    ivc::{
        sangria::incrementally_verifiable_computation::verify_ivc_externally,
        step_circuit::{trivial, AssignedCell, ConstraintSystem, Layouter},
        SangriaIVC, StepCircuit, SynthesisError,
    },
    sangria_prelude::{
        bn256::{new_default_pp, C1Affine, C1Scalar, C2Affine, C2Scalar},
        CommitmentKey, PrimeField,
    },
};

const ARITY: usize = 1;
const TABLE_SIZE: usize = 17;
const COMMITMENT_KEY_SIZE: usize = 21;

#[derive(Debug, Clone)]
struct Config {
    shared: Column<Advice>,
    a: Column<Advice>,
    b: Column<Advice>,
    c: Column<Advice>,
    q_l: Column<Fixed>,
    q_r: Column<Fixed>,
    q_o: Column<Fixed>,
    q_m: Column<Fixed>,
}

/// Standard Plonk gate `qL*a + qR*b + qO*c + qM*a*b = 0`, plus the shared column.
fn configure_with<F: PrimeField>(cs: &mut ConstraintSystem<F>, shared: Column<Advice>) -> Config {
    cs.enable_equality(shared);
    let [a, b, c] = array::from_fn(|_| cs.advice_column());
    let [q_l, q_r, q_o, q_m] = array::from_fn(|_| cs.fixed_column());
    [a, b, c].iter().for_each(|col| cs.enable_equality(*col));

    cs.create_gate("plonk", |vc| {
        let a = vc.query_advice(a, Rotation::cur());
        let b = vc.query_advice(b, Rotation::cur());
        let c = vc.query_advice(c, Rotation::cur());
        let ql = vc.query_fixed(q_l, Rotation::cur());
        let qr = vc.query_fixed(q_r, Rotation::cur());
        let qo = vc.query_fixed(q_o, Rotation::cur());
        let qm = vc.query_fixed(q_m, Rotation::cur());
        vec![ql * a.clone() + qr * b.clone() + qo * c + qm * a * b]
    });

    Config {
        shared,
        a,
        b,
        c,
        q_l,
        q_r,
        q_o,
        q_m,
    }
}

/// Shared values go in a region of their own (only the shared column), so the floor planner puts
/// them at rows 0.. of advice column 0 in every circuit.
fn assign_shared<F: PrimeField>(
    layouter: &mut impl Layouter<F>,
    config: &Config,
    shared: &[F; 2],
) -> Result<[AssignedCell<F, F>; 2], Error> {
    layouter.assign_region(
        || "shared values",
        |mut region| {
            let s0 = region.assign_advice(|| "s0", config.shared, 0, || Value::known(shared[0]))?;
            let s1 = region.assign_advice(|| "s1", config.shared, 1, || Value::known(shared[1]))?;
            Ok([s0, s1])
        },
    )
}

/// One gate row: `out = qL*l + qR*r + qM*l*r` (with qO = -1), copying `l` and `r` in.
fn gate_row<F: PrimeField>(
    region: &mut halo2_proofs::circuit::Region<'_, F>,
    config: &Config,
    offset: usize,
    l: &AssignedCell<F, F>,
    r: &AssignedCell<F, F>,
    [ql, qr, qm]: [F; 3],
) -> Result<AssignedCell<F, F>, Error> {
    l.copy_advice(|| "l", region, config.a, offset)?;
    r.copy_advice(|| "r", region, config.b, offset)?;
    let out = l
        .value()
        .copied()
        .zip(r.value().copied())
        .map(|(l, r)| ql * l + qr * r + qm * l * r);
    let out = region.assign_advice(|| "out", config.c, offset, || out)?;
    for (col, val) in [
        (config.q_l, ql),
        (config.q_r, qr),
        (config.q_o, -F::ONE),
        (config.q_m, qm),
    ] {
        region.assign_fixed(|| "q", col, offset, || Value::known(val))?;
    }
    Ok(out)
}

/// z' = z + s0 * s1
struct MulCircuit<F: PrimeField> {
    shared: [F; 2],
}

/// z' = s0 * z + s1
struct AffineCircuit<F: PrimeField> {
    shared: [F; 2],
}

macro_rules! impl_step_circuit {
    ($circuit:ident, |$config:ident, $region:ident, $z:ident, $s:ident| $body:block) => {
        impl<F: PrimeField> StepCircuit<ARITY, F> for $circuit<F> {
            type Config = Config;

            const SHARED_COLUMN: bool = true;

            fn configure(cs: &mut ConstraintSystem<F>) -> Self::Config {
                // Standalone use (e.g. `process_step`): allocate our own shared column.
                let shared = cs.advice_column();
                configure_with(cs, shared)
            }

            fn configure_with_shared_column(
                cs: &mut ConstraintSystem<F>,
                shared: Column<Advice>,
            ) -> Self::Config {
                configure_with(cs, shared)
            }

            fn synthesize_step(
                &self,
                $config: Self::Config,
                layouter: &mut impl Layouter<F>,
                z_i: &[AssignedCell<F, F>; ARITY],
            ) -> Result<[AssignedCell<F, F>; ARITY], SynthesisError> {
                let $s = assign_shared(layouter, &$config, &self.shared)?;
                let out = layouter.assign_region(
                    || "body",
                    |mut $region| {
                        let $z = &z_i[0];
                        $body
                    },
                )?;
                Ok([out])
            }
        }
    };
}

impl_step_circuit!(MulCircuit, |config, region, z, s| {
    let t = gate_row(&mut region, &config, 0, &s[0], &s[1], [F::ZERO, F::ZERO, F::ONE])?;
    gate_row(&mut region, &config, 1, z, &t, [F::ONE, F::ONE, F::ZERO])
});

impl_step_circuit!(AffineCircuit, |config, region, z, s| {
    let t = gate_row(&mut region, &config, 0, &s[0], z, [F::ZERO, F::ZERO, F::ONE])?;
    gate_row(&mut region, &config, 1, &t, &s[1], [F::ONE, F::ONE, F::ZERO])
});

/// Prove one chain over `steps`, verify it natively and externally, and return its IC.
fn prove_chain<SC: StepCircuit<ARITY, C1Scalar>>(label: &str, steps: &[SC]) -> C2Scalar {
    let sc2 = trivial::Circuit::<1, C2Scalar>::default();
    // Deterministic setup: both chains share the primary generators, so equal shared values give
    // equal shared-column commitments.
    let pk = CommitmentKey::<C1Affine>::setup(COMMITMENT_KEY_SIZE, b"bn256");
    let sk = CommitmentKey::<C2Affine>::setup(COMMITMENT_KEY_SIZE, b"grumpkin");
    let pp = new_default_pp::<ARITY, _, 1, _>(
        TABLE_SIZE as u32,
        pk,
        &steps[0],
        TABLE_SIZE as u32,
        sk,
        &sc2,
    );
    let (decider_pp, decider_vp) =
        SangriaIVC::<ARITY, 1, Bn256Cycle, _, _>::decider_setup(&pp).unwrap();

    let mut ivc = SangriaIVC::<ARITY, 1, Bn256Cycle, _, _>::new(
        &pp,
        &steps[0],
        [C1Scalar::from(1)],
        &sc2,
        [C2Scalar::from(0)],
        true,
    )
    .unwrap();
    for step in &steps[1..] {
        ivc.fold_step(&pp, step, &sc2).unwrap();
    }

    let artifact = ivc.produce_proof_artifact(&pp, &decider_pp).unwrap();
    ivc.verify(&pp).unwrap();
    verify_ivc_externally(&pp, &decider_vp, &artifact).unwrap();
    assert_eq!(artifact.secondary_z_0, [C2Scalar::from(0)], "{label}: IC must start at 0");

    let ic = artifact.secondary_z_i[0];
    println!("{label}: primary z = {:?}, IC = {ic:?}", artifact.primary_z_i);
    ic
}

fn main() {
    tracing_subscriber::fmt()
        .with_env_filter("info,sirius=warn")
        .init();

    let shared: Vec<[C1Scalar; 2]> = (1..=4u64)
        .map(|i| [C1Scalar::from(i), C1Scalar::from(10 * i + 3)])
        .collect();
    let mut tampered = shared.clone();
    tampered[2][1] += C1Scalar::from(1);

    let mul: Vec<_> = shared.iter().map(|&s| MulCircuit { shared: s }).collect();
    let affine: Vec<_> = shared.iter().map(|&s| AffineCircuit { shared: s }).collect();
    let affine_tampered: Vec<_> = tampered.iter().map(|&s| AffineCircuit { shared: s }).collect();

    let ic_mul = prove_chain("mul", &mul);
    let ic_affine = prove_chain("affine", &affine);
    let ic_tampered = prove_chain("affine (tampered)", &affine_tampered);

    assert_eq!(
        ic_mul, ic_affine,
        "different circuits over the same shared values must give the same IC"
    );
    assert_ne!(
        ic_affine, ic_tampered,
        "changing a shared value must change the IC"
    );
    println!("shared-column incremental commitments: OK");
}
