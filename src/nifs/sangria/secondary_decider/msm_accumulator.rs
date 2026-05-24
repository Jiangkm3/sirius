// src/nifs/sangria/secondary_decider/msm_accumulator.rs

//! Accumulator for batching IPA verifications into a single final MSM.
//!
//! After each IPA verification produces a deferred check (s, expected_commitment),
//! the accumulator adds it with a random scalar weight. The final MSM check covers
//! all queued IPAs simultaneously.

use halo2_proofs::{
    arithmetic::{best_multiexp, CurveAffine},
    halo2curves::{
        ff::PrimeFieldBits,
        group::{Curve, Group},
    },
};

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField},
    nifs::sangria::{ipa::IpaDeferredCheck, VerifyError},
    poseidon::ROTrait,
};

/// Accumulates IPA deferred checks for a single final MSM verification.
///
/// All IPAs must use generators from the same `ck`. Different IPAs may
/// use different slices of `ck`; the accumulator zero-pads each s vector
/// into the full generator space.
pub struct MsmAccumulator<'a, C: CurveAffine> {
    /// The full generator vector. All IPAs use subsets of this.
    generators: &'a [C],
    /// Accumulated s vector, length = generators.len().
    /// After processing K IPAs: s_combined = Σ_k γ_k · s_k (with zero-padding).
    accumulated_s: Vec<C::ScalarExt>,
    /// Accumulated commitment claim: Σ_k γ_k · expected_commitment_k.
    accumulated_commit: C::CurveExt,
    /// Number of IPAs queued so far.
    num_queued: usize,
}

impl<'a, C: CurveAffine> MsmAccumulator<'a, C>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    /// Create a new accumulator over the given generator set.
    pub fn new(generators: &'a [C]) -> Self {
        Self {
            generators,
            accumulated_s: vec![C::ScalarExt::ZERO; generators.len()],
            accumulated_commit: C::CurveExt::identity(),
            num_queued: 0,
        }
    }

    /// Add a deferred IPA check to the accumulator.
    ///
    /// Derives a fresh random weight γ from the transcript (binding to the
    /// check's data) and folds the check in.
    pub fn add(
        &mut self,
        check: IpaDeferredCheck<C>,
        transcript: &mut impl ROTrait<C::Base>,
    ) -> Result<(), VerifyError> {
        if check.generator_start + check.generator_len > self.generators.len() {
            return Err(VerifyError::OpeningFailed {
                error: format!(
                    "IPA generator range [{}, {}) exceeds accumulator capacity {}",
                    check.generator_start,
                    check.generator_start + check.generator_len,
                    self.generators.len()
                ),
            });
        }

        let gamma: C::ScalarExt = if self.num_queued == 0 {
            C::ScalarExt::ONE
        } else {
            // Use the transcript to squeeze gamma, but DO NOT absorb gamma back.
            // The main transcript must stay in sync with the prover's view.
            transcript.squeeze(NUM_CHALLENGE_BITS)
        };

        // Add gamma * s into the accumulated s, at the correct offset.
        for (i, s_i) in check.s.iter().enumerate() {
            self.accumulated_s[check.generator_start + i] += gamma * *s_i;
        }

        // Add gamma * expected_commitment.
        self.accumulated_commit += check.expected_commitment * gamma;

        self.num_queued += 1;
        Ok(())
    }

    /// Finalize: compute the single MSM and check it matches the accumulated commit.
    pub fn finalize(self) -> Result<(), VerifyError> {
        if self.num_queued == 0 {
            return Ok(());
        }

        let result = best_multiexp(&self.accumulated_s, self.generators);
        if result.to_affine() != self.accumulated_commit.to_affine() {
            return Err(VerifyError::OpeningFailed {
                error: format!(
                    "batched MSM check failed: {} IPAs accumulated",
                    self.num_queued
                ),
            });
        }
        Ok(())
    }
}
