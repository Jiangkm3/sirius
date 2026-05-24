//! Accumulator for batching IPA verifications into a single final MSM.
//!
//! After each IPA verification produces a deferred check (s, expected_commitment),
//! the accumulator adds it with a transcript-derived weight γ. The final MSM
//! check covers all queued IPAs simultaneously.
//!
//! For soundness across multiple chunks, the accumulator maintains its own
//! internal transcript. Each γ depends on all previously added IPAs, so a
//! cheating prover cannot craft later IPAs to cancel out earlier ones.

use halo2_proofs::{
    arithmetic::{best_multiexp, CurveAffine},
    halo2curves::{ff::PrimeFieldBits, group::{Curve, Group}},
};

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField},
    nifs::sangria::{ipa::IpaDeferredCheck, VerifyError},
    poseidon::ROTrait,
    util::ScalarToBase,
};

/// Accumulates IPA deferred checks for a single final MSM verification.
///
/// All IPAs must use generators from the same `ck`. Different IPAs may
/// use different slices of `ck`; the accumulator zero-pads each s vector
/// into the full generator space.
///
/// The internal transcript binds γ to all preceding IPAs' data, which is
/// what makes cross-chunk batching sound: the prover commits to ALL chunks
/// before any γ is revealed, and cannot tailor a later chunk's proofs to
/// cancel inconsistencies in earlier ones.
pub struct MsmAccumulator<'a, C: CurveAffine, RO: ROTrait<C::Base>> {
    /// The full generator vector. All IPAs use subsets of this.
    generators: &'a [C],
    /// Accumulated s vector, length = generators.len().
    /// After processing K IPAs: s_combined = Σ_k γ_k · s_k (with zero-padding).
    accumulated_s: Vec<C::ScalarExt>,
    /// Accumulated commitment claim: Σ_k γ_k · expected_commitment_k.
    accumulated_commit: C::CurveExt,
    /// Number of IPAs queued so far.
    num_queued: usize,
    /// Internal transcript used solely for deriving γ values.
    /// Persists across chunks for cross-chunk soundness.
    internal_transcript: RO,
}

impl<'a, C: CurveAffine, RO: ROTrait<C::Base>> MsmAccumulator<'a, C, RO>
where
    C::Base: FromUniformBytes<64> + PrimeFieldBits,
    C::ScalarExt: PrimeField + PrimeFieldBits + FromUniformBytes<64>,
{
    /// Create a new accumulator.
    ///
    /// `initial_transcript`: a fresh transcript (typically constructed from the
    /// same RO constants the verifier uses elsewhere). It will be used only for
    /// deriving γ values and does not need to be coordinated with any other
    /// transcript in the system.
    pub fn new(generators: &'a [C], initial_transcript: RO) -> Self {
        Self {
            generators,
            accumulated_s: vec![C::ScalarExt::ZERO; generators.len()],
            accumulated_commit: C::CurveExt::identity(),
            num_queued: 0,
            internal_transcript: initial_transcript,
        }
    }

    /// Add a deferred IPA check to the accumulator.
    ///
    /// Binds the check's data into the internal transcript so γ depends on
    /// every previously added IPA. The first IPA uses γ = 1 (no randomization
    /// needed when there's nothing yet to combine with).
    pub fn add(&mut self, check: IpaDeferredCheck<C>) -> Result<(), VerifyError> {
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

        // Bind γ to this check's data.
        let expected_aff = check.expected_commitment.to_affine();
        self.internal_transcript.absorb_point(&expected_aff);
        self.internal_transcript.absorb_field(
            C::scalar_to_base(&C::ScalarExt::from(check.generator_start as u64)).unwrap(),
        );
        self.internal_transcript.absorb_field(
            C::scalar_to_base(&C::ScalarExt::from(check.generator_len as u64)).unwrap(),
        );

        let gamma: C::ScalarExt = if self.num_queued == 0 {
            C::ScalarExt::ONE
        } else {
            self.internal_transcript.squeeze(NUM_CHALLENGE_BITS)
        };

        // Fold check into the accumulator.
        for (i, s_i) in check.s.iter().enumerate() {
            self.accumulated_s[check.generator_start + i] += gamma * *s_i;
        }
        self.accumulated_commit += check.expected_commitment * gamma;

        self.num_queued += 1;
        Ok(())
    }

    /// Finalize: compute the single MSM and check it matches the accumulated
    /// expected commitment.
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

    /// Number of IPAs queued so far. Useful for diagnostics.
    pub fn num_queued(&self) -> usize {
        self.num_queued
    }
}