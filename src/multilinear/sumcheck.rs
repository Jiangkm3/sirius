//! Sumcheck protocol over multilinear polynomials.
//!
//! Proves Σ_{x ∈ {0,1}^k} f(x) = claimed_sum where the verifier can
//! evaluate f at a single point (typically via PCS openings + composition).
//!
//! Per round, the prover sends a univariate polynomial in evaluation form
//! over {0, 1, 2, ..., d}, where d is the per-variable degree of f.

use halo2_proofs::arithmetic::{CurveAffine, Field};
use serde::{Deserialize, Serialize};

use crate::constants::NUM_CHALLENGE_BITS;
use crate::{
    ff::{FromUniformBytes, PrimeField},
    nifs::sangria::VerifyError,
    poseidon::ROTrait,
    util::ScalarToBase,
};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SumcheckProof<F: PrimeField> {
    pub round_polys: Vec<Vec<F>>,
}

pub struct SumcheckOutput<F: PrimeField> {
    pub challenges: Vec<F>,
    pub final_eval: F,
}

/// Prove a sumcheck claim. The transcript is the IPA-style transcript
/// (absorbs curve base field elements; squeezes any field).
pub fn sumcheck_prove<C: CurveAffine, Combine>(
    polys: &mut [Vec<C::ScalarExt>],
    degree: usize,
    combine: Combine,
    claimed_sum: C::ScalarExt,
    k: usize,
    transcript: &mut impl ROTrait<C::Base>,
) -> (SumcheckProof<C::ScalarExt>, SumcheckOutput<C::ScalarExt>)
where
    C::ScalarExt: PrimeField + Send + Sync,
    C::Base: FromUniformBytes<64>,
    Combine: Fn(&[C::ScalarExt]) -> C::ScalarExt + Sync,
{
    assert!(polys.iter().all(|p| p.len() == 1 << k));

    let mut round_polys = Vec::with_capacity(k);
    let mut current_sum = claimed_sum;
    let mut challenges = Vec::with_capacity(k);

    // preallocate the buffer once outside the loop:
    let mut combined_inputs = vec![C::ScalarExt::ZERO; polys.len()];

    for round in 0..k {
        let half = polys[0].len() / 2;
        let mut round_evals = vec![C::ScalarExt::ZERO; degree + 1];

        for (t_idx, round_eval) in round_evals.iter_mut().enumerate() {
            let t = C::ScalarExt::from(t_idx as u64);
            let one_minus_t = C::ScalarExt::ONE - t;

            let sum: C::ScalarExt = (0..half)
                .map(|i| {
                    // Fill the preallocated buffer.
                    for (j, p) in polys.iter().enumerate() {
                        combined_inputs[j] = one_minus_t * p[i] + t * p[i + half];
                    }
                    combine(&combined_inputs)
                })
                .fold(C::ScalarExt::ZERO, |acc, v| acc + v);

            *round_eval = sum;
        }

        debug_assert_eq!(
            round_evals[0] + round_evals[1],
            current_sum,
            "sumcheck round {} consistency check failed",
            round
        );

        // Absorb round polynomial (as base field elements via scalar_to_base).
        for eval in &round_evals {
            transcript.absorb_field(C::scalar_to_base(eval).unwrap());
        }

        // Squeeze a scalar field challenge.
        let r: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
        transcript.absorb_field(C::scalar_to_base(&r).unwrap());

        current_sum = lagrange_interpolate(&round_evals, r);

        for p in polys.iter_mut() {
            let half_p = p.len() / 2;
            let one_minus_r = C::ScalarExt::ONE - r;
            for i in 0..half_p {
                p[i] = one_minus_r * p[i] + r * p[i + half_p];
            }
            p.truncate(half_p);
        }

        round_polys.push(round_evals);
        challenges.push(r);
    }

    (
        SumcheckProof { round_polys },
        SumcheckOutput {
            challenges,
            final_eval: current_sum,
        },
    )
}

pub fn sumcheck_verify<C: CurveAffine>(
    proof: &SumcheckProof<C::ScalarExt>,
    claimed_sum: C::ScalarExt,
    degree: usize,
    k: usize,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<SumcheckOutput<C::ScalarExt>, VerifyError>
where
    C::ScalarExt: PrimeField,
    C::Base: FromUniformBytes<64>,
{
    if proof.round_polys.len() != k {
        return Err(VerifyError::OpeningFailed {
            error: format!("expected {} rounds, got {}", k, proof.round_polys.len()),
        });
    }

    let mut current_sum = claimed_sum;
    let mut challenges = Vec::with_capacity(k);

    for (round, round_evals) in proof.round_polys.iter().enumerate() {
        if round_evals.len() != degree + 1 {
            return Err(VerifyError::OpeningFailed {
                error: format!("round {} bad degree", round),
            });
        }

        if round_evals[0] + round_evals[1] != current_sum {
            return Err(VerifyError::OpeningFailed {
                error: format!("sumcheck round {} consistency failed", round),
            });
        }

        for eval in round_evals {
            transcript.absorb_field(C::scalar_to_base(eval).unwrap());
        }
        let r: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
        transcript.absorb_field(C::scalar_to_base(&r).unwrap());

        current_sum = lagrange_interpolate(round_evals, r);
        challenges.push(r);
    }

    Ok(SumcheckOutput {
        challenges,
        final_eval: current_sum,
    })
}

fn lagrange_interpolate<F: PrimeField>(evals: &[F], x: F) -> F {
    let d = evals.len();
    let mut result = F::ZERO;
    for i in 0..d {
        let mut numerator = F::ONE;
        let mut denominator = F::ONE;
        for j in 0..d {
            if i == j {
                continue;
            }
            let xi = F::from(i as u64);
            let xj = F::from(j as u64);
            numerator *= x - xj;
            denominator *= xi - xj;
        }
        result += evals[i] * numerator * denominator.invert().unwrap();
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poseidon::{PoseidonRO, ROPair};
    use halo2_proofs::{
        arithmetic::Field,
        halo2curves::bn256::{Fq, Fr, G1Affine},
    };
    use rand::{rngs::OsRng, RngCore};

    // Transcript over the BASE field of G1Affine (which is Fq).
    // Sumcheck operates on scalars (Fr) but the transcript absorbs
    // base-field elements; scalar challenges are squeezed cross-field.
    type RO = <PoseidonRO<5, 4> as ROPair<Fq>>::OffCircuit;

    fn fresh_transcript() -> RO {
        let constants = <RO as ROTrait<Fq>>::Constants::new(10, 60);
        <RO as ROTrait<Fq>>::new(constants)
    }

    #[test]
    fn sumcheck_simple_linear() {
        // Prove Σ f(x) over {0,1}^k = claimed.
        // combine(inputs) = inputs[0]. Degree = 1.
        let k = 4;
        let n = 1 << k;
        let mut rng = OsRng;

        let f: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
        let claimed_sum: Fr = f.iter().copied().sum();

        let mut polys = vec![f.clone()];
        let mut prover_t = fresh_transcript();
        let (proof, _prover_output) = sumcheck_prove::<G1Affine, _>(
            &mut polys,
            1, // degree
            |inputs| inputs[0],
            claimed_sum,
            k,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let output = sumcheck_verify::<G1Affine>(&proof, claimed_sum, 1, k, &mut verifier_t)
            .expect("verification should succeed");

        // Verify: f(challenges) should equal output.final_eval.
        let expected = super::super::mle::evaluate_mle(&f, &output.challenges);
        assert_eq!(expected, output.final_eval);
    }

    #[test]
    fn sumcheck_quadratic_combine() {
        // Prove Σ f(x) · g(x) over {0,1}^k = claimed.
        // combine(inputs) = inputs[0] * inputs[1]. Degree = 2.
        let k = 3;
        let n = 1 << k;
        let mut rng = OsRng;

        let f: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
        let g: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
        let claimed_sum: Fr = f.iter().zip(g.iter()).map(|(a, b)| *a * b).sum();

        let mut polys = vec![f.clone(), g.clone()];
        let mut prover_t = fresh_transcript();
        let (proof, _) = sumcheck_prove::<G1Affine, _>(
            &mut polys,
            2,
            |inputs| inputs[0] * inputs[1],
            claimed_sum,
            k,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let output = sumcheck_verify::<G1Affine>(&proof, claimed_sum, 2, k, &mut verifier_t)
            .expect("verification should succeed");

        let f_at_r = super::super::mle::evaluate_mle(&f, &output.challenges);
        let g_at_r = super::super::mle::evaluate_mle(&g, &output.challenges);
        assert_eq!(f_at_r * g_at_r, output.final_eval);
    }

    #[test]
    fn sumcheck_rejects_wrong_sum() {
        let k = 3;
        let n = 1 << k;
        let mut rng = OsRng;

        let f: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
        let true_sum: Fr = f.iter().copied().sum();
        let wrong_sum = true_sum + Fr::ONE;

        let mut polys = vec![f.clone()];
        let mut prover_t = fresh_transcript();
        // Prover proves with the true sum.
        let (proof, _) = sumcheck_prove::<G1Affine, _>(
            &mut polys,
            1,
            |inputs| inputs[0],
            true_sum,
            k,
            &mut prover_t,
        );

        // Verifier checks against the wrong sum.
        let mut verifier_t = fresh_transcript();
        let result = sumcheck_verify::<G1Affine>(&proof, wrong_sum, 1, k, &mut verifier_t);

        assert!(result.is_err(), "wrong claimed sum should be rejected");
    }

    #[test]
    fn sumcheck_with_eq_polynomial() {
        // Tests sumcheck with eq(x, r) · f(x), which is the pattern we'll use
        // in the gate identity check. Σ eq(x, r) · f(x) = f(r) (the MLE eval).
        let k = 4;
        let n = 1 << k;
        let mut rng = OsRng;

        let f: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
        let r_eq: Vec<Fr> = (0..k).map(|_| Fr::from(rng.next_u64())).collect();
        let eq_evals = super::super::mle::eq_evals_on_hypercube(&r_eq);

        // The expected sum is f(r_eq) by definition of multilinear evaluation.
        let claimed_sum = super::super::mle::evaluate_mle(&f, &r_eq);

        let mut polys = vec![eq_evals.clone(), f.clone()];
        let mut prover_t = fresh_transcript();
        let (proof, _) = sumcheck_prove::<G1Affine, _>(
            &mut polys,
            2, // eq is degree 1, f is degree 1, product is degree 2 per variable
            |inputs| inputs[0] * inputs[1],
            claimed_sum,
            k,
            &mut prover_t,
        );

        let mut verifier_t = fresh_transcript();
        let output = sumcheck_verify::<G1Affine>(&proof, claimed_sum, 2, k, &mut verifier_t)
            .expect("verification should succeed");

        // At the sumcheck's challenge point, eq(*, r_eq) and f should both be
        // MLE-evaluated; their product = final_eval.
        let eq_at_r = super::super::mle::eq(&output.challenges, &r_eq);
        let f_at_r = super::super::mle::evaluate_mle(&f, &output.challenges);
        assert_eq!(eq_at_r * f_at_r, output.final_eval);
    }
}
