//! Multilinear extension utilities.
//!
//! A multilinear extension (MLE) of a function `f: {0,1}^k -> F` is the unique
//! multilinear polynomial that agrees with `f` on `{0,1}^k`. It's defined as:
//!     f_MLE(x) = Σ_{b ∈ {0,1}^k} f(b) · eq(x, b)
//! where `eq(x, b) = Π_i (x_i · b_i + (1-x_i)(1-b_i))` is the "indicator" MLE.

use crate::ff::Field;

/// Compute `eq(x, y) = Π_i (x_i · y_i + (1-x_i)(1-y_i))`.
///
/// Evaluates to 1 if x == y on the hypercube {0,1}^k, and to 0 if they differ.
/// Off the hypercube, it's the natural multilinear extension.
pub fn eq<F: Field>(x: &[F], y: &[F]) -> F {
    assert_eq!(x.len(), y.len());
    x.iter()
        .zip(y.iter())
        .map(|(xi, yi)| *xi * *yi + (F::ONE - *xi) * (F::ONE - *yi))
        .product()
}

/// Compute `eq(*, r)` evaluated at every point in {0,1}^k.
///
/// Output: vector of length 2^k where `output[i] = eq(binary(i), r)`.
///
/// Time: O(2^k) via recursive doubling.
///
/// Convention: `binary(i)` interprets bit `j` of `i` (LSB-first) as the
/// `(k-1-j)`-th coordinate. This means r[k-1] is the "low" challenge.
pub fn eq_evals_on_hypercube<F: Field>(r: &[F]) -> Vec<F> {
    let k = r.len();
    let n = 1 << k;
    let mut result = vec![F::ONE; n];
    let mut half_size = 1;

    // Process challenges from "last" to "first" so the indexing matches
    // the bit convention. r[k-1] is applied first (smallest scale).
    for j in (0..k).rev() {
        let r_j = r[j];
        let one_minus_r_j = F::ONE - r_j;

        let (lower, upper) = result[..2 * half_size].split_at_mut(half_size);
        for (s_lo, s_hi) in lower.iter_mut().zip(upper.iter_mut()) {
            *s_hi = *s_lo * r_j;
            *s_lo *= one_minus_r_j;
        }
        half_size *= 2;
    }

    result
}

/// Evaluate a multilinear polynomial (given by its evaluations on {0,1}^k) at point r ∈ F^k.
///
/// `evals` has length 2^k; result is `Σ_i evals[i] · eq(binary(i), r)`.
///
/// Time: O(2^k).
pub fn evaluate_mle<F: Field>(evals: &[F], r: &[F]) -> F {
    assert_eq!(evals.len(), 1 << r.len());
    let eq_vec = eq_evals_on_hypercube(r);
    evals.iter().zip(eq_vec.iter()).map(|(e, q)| *e * q).sum()
}

/// Partially evaluate a multilinear polynomial at the first variable.
///
/// Given evaluations of `f` on {0,1}^k as a vector of length 2^k, fix the
/// first variable to `r` and return evaluations of the resulting (k-1)-variable
/// MLE on {0,1}^{k-1}, as a vector of length 2^{k-1}.
///
/// Convention: the "first variable" is the highest-indexed bit. So:
///   new_evals[i] = (1-r) · evals[i] + r · evals[i + half]
pub fn fix_first_variable<F: Field>(evals: &[F], r: F) -> Vec<F> {
    assert!(evals.len().is_power_of_two());
    let half = evals.len() / 2;
    let one_minus_r = F::ONE - r;
    (0..half)
        .map(|i| one_minus_r * evals[i] + r * evals[i + half])
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_proofs::halo2curves::bn256::Fr;

    #[test]
    fn eq_at_boolean_points() {
        let x = vec![Fr::ZERO, Fr::ONE, Fr::ZERO];
        let y = vec![Fr::ZERO, Fr::ONE, Fr::ZERO];
        assert_eq!(eq(&x, &y), Fr::ONE, "equal points should give 1");

        let z = vec![Fr::ONE, Fr::ONE, Fr::ZERO];
        assert_eq!(eq(&x, &z), Fr::ZERO, "different points should give 0");
    }

    #[test]
    fn eq_evals_match_direct() {
        let r = vec![Fr::from(3), Fr::from(5), Fr::from(7)];
        let k = r.len();
        let n = 1 << k;

        let evals = eq_evals_on_hypercube(&r);

        for i in 0..n {
            // binary(i): bit j of i goes to coordinate (k-1-j).
            let binary: Vec<Fr> = (0..k)
                .map(|coord| {
                    let bit = (i >> (k - 1 - coord)) & 1;
                    if bit == 1 { Fr::ONE } else { Fr::ZERO }
                })
                .collect();
            let expected = eq(&binary, &r);
            assert_eq!(evals[i], expected, "mismatch at i = {}", i);
        }
    }

    #[test]
    fn evaluate_mle_at_boolean_recovers_value() {
        // For a random MLE, evaluating at a point on the hypercube should
        // recover the corresponding raw value.
        let evals = vec![
            Fr::from(2), Fr::from(3), Fr::from(5), Fr::from(7),
            Fr::from(11), Fr::from(13), Fr::from(17), Fr::from(19),
        ];
        let k = 3;

        for i in 0..(1 << k) {
            let binary: Vec<Fr> = (0..k)
                .map(|coord| {
                    let bit = (i >> (k - 1 - coord)) & 1;
                    if bit == 1 { Fr::ONE } else { Fr::ZERO }
                })
                .collect();
            assert_eq!(
                evaluate_mle(&evals, &binary),
                evals[i],
                "evaluation at hypercube point should recover raw value"
            );
        }
    }

    #[test]
    fn fix_first_variable_consistency() {
        // Fixing all variables one at a time should give the same result as
        // evaluating the MLE at the same point directly.
        let evals: Vec<Fr> = (0..16).map(Fr::from).collect();
        let r = vec![Fr::from(3), Fr::from(5), Fr::from(7), Fr::from(11)];

        let direct = evaluate_mle(&evals, &r);

        let mut current = evals.clone();
        for &r_i in &r {
            current = fix_first_variable(&current, r_i);
        }
        assert_eq!(current.len(), 1);
        assert_eq!(current[0], direct, "iterative fixing should match direct evaluation");
    }
}