//! Diagnostic: do two different step circuits that place the same shared values produce the
//! same shared-column commitment? Proves only the first step of each, and prints C_shared and
//! every non-zero row of advice column 0.

use std::array;

use halo2_proofs::{
    circuit::{Layouter, Region, Value},
    plonk::{Advice, Column, ConstraintSystem, Error, Fixed},
    poly::Rotation,
};

use crate::{
    commitment::CommitmentKey,
    cyclefold_prelude::bn256::Bn256Cycle,
    ff::{Field, PrimeField},
    ivc::{
        step_circuit::{trivial, AssignedCell},
        SangriaIVC, StepCircuit, SynthesisError,
    },
    sangria_prelude::bn256::{new_default_pp, C1Affine, C1Scalar, C2Affine, C2Scalar},
};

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
    Config { shared, a, b, c, q_l, q_r, q_o, q_m }
}

fn gate_row<F: PrimeField>(
    region: &mut Region<'_, F>,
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
    for (col, val) in [(config.q_l, ql), (config.q_r, qr), (config.q_o, -F::ONE), (config.q_m, qm)] {
        region.assign_fixed(|| "q", col, offset, || Value::known(val))?;
    }
    Ok(out)
}

/// `affine == false`: z' = z + s0 * s1; `affine == true`: z' = s0 * z + s1.
struct Step<F: PrimeField> {
    shared: [F; 2],
    affine: bool,
}

impl<F: PrimeField> StepCircuit<1, F> for Step<F> {
    type Config = Config;
    const SHARED_COLUMN: bool = true;

    fn configure(cs: &mut ConstraintSystem<F>) -> Self::Config {
        let shared = cs.advice_column();
        configure_with(cs, shared)
    }

    fn configure_with_shared_column(cs: &mut ConstraintSystem<F>, shared: Column<Advice>) -> Self::Config {
        configure_with(cs, shared)
    }

    fn synthesize_step(
        &self,
        config: Self::Config,
        layouter: &mut impl Layouter<F>,
        z_i: &[AssignedCell<F, F>; 1],
    ) -> Result<[AssignedCell<F, F>; 1], SynthesisError> {
        let s = layouter.assign_region(
            || "shared values",
            |mut region| {
                let s0 = region.assign_advice(|| "s0", config.shared, 0, || Value::known(self.shared[0]))?;
                let s1 = region.assign_advice(|| "s1", config.shared, 1, || Value::known(self.shared[1]))?;
                Ok([s0, s1])
            },
        )?;
        let out = layouter.assign_region(
            || "body",
            |mut region| {
                let z = &z_i[0];
                if self.affine {
                    let t = gate_row(&mut region, &config, 0, &s[0], z, [F::ZERO, F::ZERO, F::ONE])?;
                    gate_row(&mut region, &config, 1, &t, &s[1], [F::ONE, F::ONE, F::ZERO])
                } else {
                    let t = gate_row(&mut region, &config, 0, &s[0], &s[1], [F::ZERO, F::ZERO, F::ONE])?;
                    gate_row(&mut region, &config, 1, z, &t, [F::ONE, F::ONE, F::ZERO])
                }
            },
        )?;
        Ok([out])
    }
}

/// Run step 0 only; return (C_shared, non-zero rows of advice column 0).
fn first_step(affine: bool) -> (C1Affine, Vec<(usize, C1Scalar)>) {
    const K: u32 = 17;
    let shared = [C1Scalar::from(1), C1Scalar::from(13)];
    let sc1 = Step { shared, affine };
    let sc2 = trivial::Circuit::<1, C2Scalar>::default();
    let pk = CommitmentKey::<C1Affine>::setup(21, b"bn256");
    let sk = CommitmentKey::<C2Affine>::setup(21, b"grumpkin");
    let pp = new_default_pp::<1, _, 1, _>(K, pk, &sc1, K, sk, &sc2);
    let ivc = SangriaIVC::<1, 1, Bn256Cycle, _, _>::new(
        &pp,
        &sc1,
        [C1Scalar::from(1)],
        &sc2,
        [C2Scalar::ZERO],
        false,
    )
    .unwrap();

    let trace = &ivc.primary.relaxed_trace;
    let n = 1usize << K;
    let column0 = trace.W.W[0][..n]
        .iter()
        .enumerate()
        .filter(|(_, v)| !bool::from(v.is_zero()))
        .map(|(row, v)| (row, *v))
        .collect();
    (*trace.U.W_commitments.last().unwrap(), column0)
}

#[test]
#[ignore = "diagnostic; run with --release --ignored --nocapture"]
fn shared_commitment_independent_of_circuit() {
    let (c_mul, col_mul) = first_step(false);
    let (c_affine, col_affine) = first_step(true);
    println!("mul:    C_shared = {c_mul:?}\n        column 0 non-zero rows = {col_mul:?}");
    println!("affine: C_shared = {c_affine:?}\n        column 0 non-zero rows = {col_affine:?}");
    assert_eq!(col_mul, col_affine, "column 0 contents differ");
    assert_eq!(c_mul, c_affine, "same column 0 but different commitments");
}
