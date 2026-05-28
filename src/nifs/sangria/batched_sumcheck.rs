//! Batched sumcheck: combine K sumcheck instances proving claims over the
//! same hypercube dimension and per-variable degree into ONE sumcheck.
//!
//! Each instance k proves Σ_{x ∈ {0,1}^dim} g_k(x) = H_k.
//! All instances share the same `dim` and the same per-variable degree `d`.
//!
//! The combine closure takes the INSTANCE INDEX plus that instance's per-poly
//! values at a point, and returns g_k(point). This lets each instance use
//! per-chunk constants (e.g. relaxed-instance challenges and u for gate
//! identity) that differ across instances.

use halo2_proofs::arithmetic::CurveAffine;

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField},
    multilinear::sumcheck::{SumcheckOutput, SumcheckProof},
    nifs::sangria::VerifyError,
    poseidon::ROTrait,
    util::ScalarToBase,
};

/// Run a batched sumcheck over K instances.
///
/// `instance_polys[k]` is the list of multilinear polynomials for instance k.
/// All instances must have the same poly structure (same count, same length).
///
/// `combine(k, values)` computes g_k(point) given instance k's per-poly values
/// at `point`. The `k` lets the closure read per-instance constants.
///
/// `degree` is the per-variable degree of g_k. `dim` = log2(hypercube size).
///
/// `gammas` are the K batching scalars (caller derives them from the transcript
/// BEFORE calling, so they bind to all instances' commitments).
///
/// Returns (proof, output, per-instance final poly values). The caller uses the
/// final poly values for the endpoint check and to feed IPA openings.
pub fn batched_sumcheck_prove<C: CurveAffine>(
    instance_polys: &mut [Vec<Vec<C::ScalarExt>>],
    gammas: &[C::ScalarExt],
    degree: usize,
    combine: impl Fn(usize, &[C::ScalarExt]) -> C::ScalarExt + Sync,
    claimed_sums: &[C::ScalarExt],
    dim: usize,
    transcript: &mut impl ROTrait<C::Base>,
) -> (
    SumcheckProof<C::ScalarExt>,
    SumcheckOutput<C::ScalarExt>,
    Vec<Vec<C::ScalarExt>>,
)
where
    C::Base: FromUniformBytes<64>,
    C::ScalarExt: PrimeField + FromUniformBytes<64> + Send + Sync,
{
    type F<C> = <C as CurveAffine>::ScalarExt;

    let k_instances = instance_polys.len();
    assert_eq!(gammas.len(), k_instances);
    assert_eq!(claimed_sums.len(), k_instances);
    assert!(k_instances > 0);

    let num_polys = instance_polys[0].len();
    for inst in instance_polys.iter() {
        assert_eq!(inst.len(), num_polys);
    }

    let mut current_sum: F<C> = claimed_sums
        .iter()
        .zip(gammas.iter())
        .map(|(h, g)| *h * *g)
        .sum();

    let mut round_polys: Vec<Vec<F<C>>> = Vec::with_capacity(dim);
    let mut challenges: Vec<F<C>> = Vec::with_capacity(dim);

    for _round in 0..dim {
        let half = instance_polys[0][0].len() / 2;

        let mut round_evals = vec![F::<C>::ZERO; degree + 1];

        for (t_idx, round_eval) in round_evals.iter_mut().enumerate() {
            let t = F::<C>::from(t_idx as u64);
            let one_minus_t = F::<C>::ONE - t;

            let mut sum = F::<C>::ZERO;
            let mut buf: Vec<F<C>> = Vec::with_capacity(num_polys);

            for i in 0..half {
                let mut combined_at_i = F::<C>::ZERO;
                for (k, inst) in instance_polys.iter().enumerate() {
                    buf.clear();
                    for p in inst.iter().take(num_polys) {
                        buf.push(one_minus_t * p[i] + t * p[i + half]);
                    }
                    combined_at_i += gammas[k] * combine(k, &buf);
                }
                sum += combined_at_i;
            }

            *round_eval = sum;
        }

        debug_assert_eq!(
            round_evals[0] + round_evals[1],
            current_sum,
            "batched sumcheck round consistency failed"
        );

        for eval in &round_evals {
            transcript.absorb_field(C::scalar_to_base(eval).unwrap());
        }

        let r: F<C> = transcript.squeeze(NUM_CHALLENGE_BITS);
        transcript.absorb_field(C::scalar_to_base(&r).unwrap());

        current_sum = lagrange_interpolate(&round_evals, r);

        let one_minus_r = F::<C>::ONE - r;
        for inst in instance_polys.iter_mut() {
            for p in inst.iter_mut() {
                let half_p = p.len() / 2;
                for i in 0..half_p {
                    p[i] = one_minus_r * p[i] + r * p[i + half_p];
                }
                p.truncate(half_p);
            }
        }

        round_polys.push(round_evals);
        challenges.push(r);
    }

    let final_values: Vec<Vec<F<C>>> = instance_polys
        .iter()
        .map(|inst| inst.iter().map(|p| p[0]).collect())
        .collect();

    let output = SumcheckOutput {
        challenges,
        final_eval: current_sum,
    };

    (SumcheckProof { round_polys }, output, final_values)
}

/// Verify a batched sumcheck. Returns the output (challenges + final eval).
/// The caller does the endpoint check using per-instance final values.
pub fn batched_sumcheck_verify<C: CurveAffine>(
    proof: &SumcheckProof<C::ScalarExt>,
    gammas: &[C::ScalarExt],
    claimed_sums: &[C::ScalarExt],
    degree: usize,
    dim: usize,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<SumcheckOutput<C::ScalarExt>, VerifyError>
where
    C::Base: FromUniformBytes<64>,
    C::ScalarExt: PrimeField + FromUniformBytes<64>,
{
    type F<C> = <C as CurveAffine>::ScalarExt;

    if proof.round_polys.len() != dim {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "batched sumcheck wrong round count: expected {}, got {}",
                dim,
                proof.round_polys.len()
            ),
        });
    }

    let mut current_sum: F<C> = claimed_sums
        .iter()
        .zip(gammas.iter())
        .map(|(h, g)| *h * *g)
        .sum();

    let mut challenges = Vec::with_capacity(dim);

    for round_evals in &proof.round_polys {
        if round_evals.len() != degree + 1 {
            return Err(VerifyError::OpeningFailed {
                error: "batched sumcheck wrong round poly degree".into(),
            });
        }

        if round_evals[0] + round_evals[1] != current_sum {
            return Err(VerifyError::OpeningFailed {
                error: "batched sumcheck round consistency failed".into(),
            });
        }

        for eval in round_evals {
            transcript.absorb_field(C::scalar_to_base(eval).unwrap());
        }

        let r: F<C> = transcript.squeeze(NUM_CHALLENGE_BITS);
        transcript.absorb_field(C::scalar_to_base(&r).unwrap());

        current_sum = lagrange_interpolate(round_evals, r);
        challenges.push(r);
    }

    Ok(SumcheckOutput {
        challenges,
        final_eval: current_sum,
    })
}

fn lagrange_interpolate<F: PrimeField>(evals: &[F], r: F) -> F {
    let n = evals.len();
    let points: Vec<F> = (0..n).map(|i| F::from(i as u64)).collect();

    let mut result = F::ZERO;
    for i in 0..n {
        let mut term = evals[i];
        for j in 0..n {
            if i != j {
                let denom = points[i] - points[j];
                term *= (r - points[j]) * denom.invert().unwrap();
            }
        }
        result += term;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_proofs::halo2curves::bn256::{Fq, Fr, G1Affine};
    use rand::{rngs::OsRng, RngCore};

    use crate::poseidon::{PoseidonRO, ROPair};

    type RO = <PoseidonRO<5, 4> as ROPair<Fq>>::OffCircuit;

    fn fresh_transcript() -> RO {
        let constants = <RO as ROTrait<Fq>>::Constants::new(10, 60);
        <RO as ROTrait<Fq>>::new(constants)
    }

    #[test]
    fn batched_sumcheck_roundtrip() {
        let k_instances = 4;
        let dim = 5;
        let n = 1 << dim;
        let mut rng = OsRng;

        let mut instance_polys: Vec<Vec<Vec<Fr>>> = Vec::new();
        let mut claimed_sums: Vec<Fr> = Vec::new();

        for _ in 0..k_instances {
            let a: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
            let b: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
            let h: Fr = a.iter().zip(b.iter()).map(|(x, y)| *x * *y).sum();
            instance_polys.push(vec![a, b]);
            claimed_sums.push(h);
        }

        // Combine ignores the instance index here (same rule for all).
        let combine = |_k: usize, inputs: &[Fr]| -> Fr { inputs[0] * inputs[1] };
        let degree = 2;

        let gammas: Vec<Fr> = {
            let mut g = vec![Fr::ONE];
            for i in 1..k_instances {
                g.push(Fr::from((i + 7) as u64));
            }
            g
        };

        let mut prover_polys = instance_polys.clone();
        let mut prover_t = fresh_transcript();
        let (proof, output, final_values) = batched_sumcheck_prove::<G1Affine>(
            &mut prover_polys,
            &gammas,
            degree,
            combine,
            &claimed_sums,
            dim,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let verify_output = batched_sumcheck_verify::<G1Affine>(
            &proof, &gammas, &claimed_sums, degree, dim, &mut verifier_t,
        )
        .expect("verification should succeed");

        assert_eq!(output.challenges, verify_output.challenges);

        let endpoint: Fr = (0..k_instances)
            .map(|k| gammas[k] * combine(k, &final_values[k]))
            .sum();

        assert_eq!(endpoint, verify_output.final_eval);
    }

    /// Test with a per-instance constant baked into the combine, to exercise
    /// the instance-index path. g_k(x) = c_k · a_k(x) · b_k(x).
    #[test]
    fn batched_sumcheck_per_instance_constant() {
        let k_instances = 4;
        let dim = 4;
        let n = 1 << dim;
        let mut rng = OsRng;

        let per_instance_const: Vec<Fr> =
            (0..k_instances).map(|i| Fr::from((i * 3 + 1) as u64)).collect();

        let mut instance_polys: Vec<Vec<Vec<Fr>>> = Vec::new();
        let mut claimed_sums: Vec<Fr> = Vec::new();

        for k in 0..k_instances {
            let a: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
            let b: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
            let h: Fr = a
                .iter()
                .zip(b.iter())
                .map(|(x, y)| per_instance_const[k] * *x * *y)
                .sum();
            instance_polys.push(vec![a, b]);
            claimed_sums.push(h);
        }

        let consts = per_instance_const.clone();
        let combine = move |k: usize, inputs: &[Fr]| -> Fr {
            consts[k] * inputs[0] * inputs[1]
        };

        let gammas: Vec<Fr> = (0..k_instances)
            .map(|i| if i == 0 { Fr::ONE } else { Fr::from((i + 5) as u64) })
            .collect();

        let mut prover_polys = instance_polys.clone();
        let mut prover_t = fresh_transcript();
        let (proof, _output, final_values) = batched_sumcheck_prove::<G1Affine>(
            &mut prover_polys, &gammas, 2, &combine, &claimed_sums, dim, &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let verify_output = batched_sumcheck_verify::<G1Affine>(
            &proof, &gammas, &claimed_sums, 2, dim, &mut verifier_t,
        )
        .expect("verification should succeed");

        let endpoint: Fr = (0..k_instances)
            .map(|k| gammas[k] * combine(k, &final_values[k]))
            .sum();

        assert_eq!(endpoint, verify_output.final_eval);
    }

    #[test]
    fn batched_sumcheck_rejects_wrong_sum() {
        let k_instances = 2;
        let dim = 4;
        let n = 1 << dim;
        let mut rng = OsRng;

        let mut instance_polys: Vec<Vec<Vec<Fr>>> = Vec::new();
        let mut claimed_sums: Vec<Fr> = Vec::new();

        for _ in 0..k_instances {
            let a: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
            let b: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
            let h: Fr = a.iter().zip(b.iter()).map(|(x, y)| *x * *y).sum();
            instance_polys.push(vec![a, b]);
            claimed_sums.push(h);
        }

        claimed_sums[1] += Fr::ONE;

        let combine = |_k: usize, inputs: &[Fr]| -> Fr { inputs[0] * inputs[1] };
        let gammas = vec![Fr::ONE, Fr::from(13)];

        let mut prover_polys = instance_polys.clone();
        let mut prover_t = fresh_transcript();

        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            batched_sumcheck_prove::<G1Affine>(
                &mut prover_polys, &gammas, 2, combine, &claimed_sums, dim, &mut prover_t,
            )
        }));

        match result {
            Ok((proof, _, _)) => {
                let mut verifier_t = fresh_transcript();
                let verify_result = batched_sumcheck_verify::<G1Affine>(
                    &proof, &gammas, &claimed_sums, 2, dim, &mut verifier_t,
                );
                assert!(verify_result.is_err());
            }
            Err(_) => { /* debug-mode prover panic on consistency check; OK */ }
        }
    }
}