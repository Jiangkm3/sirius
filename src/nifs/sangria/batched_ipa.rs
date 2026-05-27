//! Batched IPA: combines K independent IPA opening claims into ONE proof.
//!
//! Setup: all K claims use the SAME generator vector G of length N.
//! Claim k: `<f_k, b_k> = v_k` against commitment `C_k = <f_k, G>`.
//!
//! Method:
//!   1. Derive batching scalars γ_1, ..., γ_K from the transcript (with γ_1 = 1).
//!   2. Build f_combined = [f_1 | f_2 | ... | f_K]      (concatenation, length K·N)
//!   3. Build b_combined = [γ_1·b_1 | γ_2·b_2 | ... | γ_K·b_K]   (γ-weighted)
//!   4. The "lifted" generators are G_lifted[k·N + i] = γ_k · G_i (not materialized).
//!   5. Run ONE IPA on (f_combined, b_combined, G_lifted) of length K·N.
//!
//! Soundness: if any individual claim fails, the combined inner product
//! `<f_combined, b_combined> = Σ γ_k · v_k` fails with overwhelming probability
//! over random γ_k.

use halo2_proofs::{
    arithmetic::{best_multiexp, CurveAffine},
    halo2curves::{group::Group},
};
use serde::{Deserialize, Serialize};

use crate::{
    constants::NUM_CHALLENGE_BITS,
    ff::{Field, FromUniformBytes, PrimeField},
    group::Curve,
    nifs::sangria::{
        ipa::{double_scalar_mul, IpaProof},
        VerifyError,
    },
    poseidon::ROTrait,
    util::ScalarToBase,
};

// =====================================================================
// Public data structure
// =====================================================================

/// A batched IPA proof covering K opening claims against the same generators.
///
/// Reuses the `IpaProof` structure (rounds + a_final). The number of rounds
/// is log₂(K·N), not log₂(N).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(
    bound(serialize = "C: Serialize, C::ScalarExt: Serialize"),
    bound(deserialize = "C: Deserialize<'de>, C::ScalarExt: Deserialize<'de>")
)]
pub struct BatchedIpaProof<C: CurveAffine> {
    pub inner: IpaProof<C>,
}

// =====================================================================
// Prover
// =====================================================================

/// Inputs to the batched IPA prover.
///
/// `f_chunks[k]` and `b_chunks[k]` must be the same length N (a power of 2).
/// `commits[k]` and `values[k]` are the per-chunk (commitment, claimed value).
/// All chunks must have len N matching `generators.len()`.
pub struct BatchedIpaInputs<'a, C: CurveAffine> {
    pub generators: &'a [C],
    pub aux: &'a C,
    pub f_chunks: Vec<Vec<C::ScalarExt>>,
    pub b_chunks: Vec<Vec<C::ScalarExt>>,
    pub commits: Vec<C>,
    pub values: Vec<C::ScalarExt>,
}

impl<'a, C: CurveAffine> BatchedIpaInputs<'a, C> {
    pub fn num_chunks(&self) -> usize {
        self.f_chunks.len()
    }
    pub fn n(&self) -> usize {
        self.generators.len()
    }
}

/// Run the batched IPA prover.
///
/// The prover absorbs all K commitments and values into the transcript first,
/// then squeezes γ values, then runs ONE IPA over K·N elements.
pub fn batched_ipa_prove<C: CurveAffine>(
    inputs: &BatchedIpaInputs<'_, C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> BatchedIpaProof<C>
where
    C::Base: FromUniformBytes<64>,
{
    let k_chunks = inputs.num_chunks();
    let n = inputs.n();

    // Validate inputs.
    assert!(k_chunks.is_power_of_two(), "K must be power of 2 (pad with zeros if needed)");
    assert!(n.is_power_of_two());
    for (i, f) in inputs.f_chunks.iter().enumerate() {
        assert_eq!(f.len(), n, "chunk {} f has wrong length", i);
    }
    for (i, b) in inputs.b_chunks.iter().enumerate() {
        assert_eq!(b.len(), n, "chunk {} b has wrong length", i);
    }
    assert_eq!(inputs.commits.len(), k_chunks);
    assert_eq!(inputs.values.len(), k_chunks);

    // ----------------------------------------------------------------
    // Phase 1: Absorb all per-chunk commitments and values.
    // ----------------------------------------------------------------
    for commit in &inputs.commits {
        transcript.absorb_point(commit);
    }
    for value in &inputs.values {
        transcript.absorb_field(C::scalar_to_base(value).unwrap());
    }

    // ----------------------------------------------------------------
    // Phase 2: Squeeze γ_1 = 1, γ_2, ..., γ_K.
    // ----------------------------------------------------------------
    let mut gammas = Vec::with_capacity(k_chunks);
    gammas.push(C::ScalarExt::ONE);
    for _ in 1..k_chunks {
        let g: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
        gammas.push(g);
    }

    // ----------------------------------------------------------------
    // Phase 3: Build f_combined and b_combined.
    //   f_combined = [f_0 | f_1 | ... | f_{K-1}]            (no γ)
    //   b_combined = [γ_0·b_0 | γ_1·b_1 | ... | γ_{K-1}·b_{K-1}]
    // ----------------------------------------------------------------
    let total_len = k_chunks * n;
    let mut f_combined = Vec::with_capacity(total_len);
    let mut b_combined = Vec::with_capacity(total_len);
    for (k, (f, b)) in inputs.f_chunks.iter().zip(inputs.b_chunks.iter()).enumerate() {
        let gamma = gammas[k];
        f_combined.extend_from_slice(f);
        b_combined.extend(b.iter().map(|bi| gamma * *bi));
    }

    // ----------------------------------------------------------------
    // Phase 4: Run the IPA prover on the combined inputs.
    //
    // The generator vector is conceptually G_lifted[k·N + i] = γ_k · G[i].
    // We don't materialize G_lifted as affine points. Instead, we use the
    // structured-fold trick at round 0 to compute new generators using only
    // O(K·N) scalar muls on the original G (not O(K·N) on K different scaled
    // versions, which would be the same count but with more memory pressure).
    //
    // For simplicity, this first implementation MATERIALIZES the structured
    // generator vector after round 0. Round 0 itself uses the structure.
    // ----------------------------------------------------------------
    let inner = batched_ipa_prove_inner(
        inputs.generators,
        inputs.aux,
        &gammas,
        f_combined,
        b_combined,
        transcript,
    );

    BatchedIpaProof { inner }
}

/// Core batched IPA proving routine.
///
/// At round 0, uses the implicit lifted-generator structure.
/// At round 1+, materializes the folded generator vector and uses standard IPA.
fn batched_ipa_prove_inner<C: CurveAffine>(
    g_original: &[C],
    aux: &C,
    gammas: &[C::ScalarExt],
    f_combined: Vec<C::ScalarExt>,
    b_combined: Vec<C::ScalarExt>,
    transcript: &mut impl ROTrait<C::Base>,
) -> IpaProof<C>
where
    C::Base: FromUniformBytes<64>,
{
    let k_chunks = gammas.len();
    let n = g_original.len();
    let total_len = k_chunks * n;
    let k_rounds = total_len.trailing_zeros() as usize;

    debug_assert_eq!(f_combined.len(), total_len);
    debug_assert_eq!(b_combined.len(), total_len);
    debug_assert_eq!(1usize << k_rounds, total_len);

    let mut a = f_combined;
    let mut b = b_combined;
    let mut rounds = Vec::with_capacity(k_rounds);

    // -------------------- Round 0 (structured) --------------------
    //
    // The lifted generator at index `idx`:
    //   chunk = idx / N
    //   pos = idx % N
    //   G_lifted[idx] = γ_chunk · G[pos]
    //
    // The split into halves at K·N/2 separates the first K/2 chunks (G_L)
    // from the last K/2 chunks (G_R).
    //
    // To compute L = <a_L, G_R> + <a_L, b_R>·U:
    //   <a_L, G_R> = Σ_{chunk in [0, K/2)} Σ_{pos} a_L[chunk·N + pos] · γ_{chunk + K/2} · G[pos]
    //              = Σ_pos G[pos] · (Σ_chunk a_L[chunk·N + pos] · γ_{chunk + K/2})
    //
    // So it's an MSM over G[..N] with scalars derived from a_L and the right γ values.

    let half_total = total_len / 2;
    let (a_L, a_R) = a.split_at(half_total);
    let (b_L, b_R) = b.split_at(half_total);

    // Number of chunks on each side of the split.
    let k_half = k_chunks / 2;
    debug_assert_eq!(k_half * n, half_total);

    // Build the "L MSM" scalars: for each position pos in [0, N),
    //   l_scalars[pos] = Σ_{chunk in [0, K/2)} a_L[chunk·N + pos] · γ_{chunk + K/2}
    // Note: γ_{chunk + K/2} comes from G_R (the right half of gammas).
    let l_msm_scalars: Vec<C::ScalarExt> = (0..n)
        .map(|pos| {
            (0..k_half)
                .map(|chunk| a_L[chunk * n + pos] * gammas[chunk + k_half])
                .sum::<C::ScalarExt>()
        })
        .collect();

    let inner_lr = inner_product(a_L, b_R);
    let l_msm = best_multiexp(&l_msm_scalars, g_original);
    let l_point = (l_msm + aux.to_curve() * inner_lr).to_affine();

    // R MSM: <a_R, G_L>. G_L has γ values from the left half (gammas[chunk]).
    let r_msm_scalars: Vec<C::ScalarExt> = (0..n)
        .map(|pos| {
            (0..k_half)
                .map(|chunk| a_R[chunk * n + pos] * gammas[chunk])
                .sum::<C::ScalarExt>()
        })
        .collect();

    let inner_rl = inner_product(a_R, b_L);
    let r_msm = best_multiexp(&r_msm_scalars, g_original);
    let r_point = (r_msm + aux.to_curve() * inner_rl).to_affine();

    // Absorb L, R, squeeze u.
    transcript.absorb_point(&l_point);
    transcript.absorb_point(&r_point);
    let u: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
    let u_inv = u.invert().expect("nonzero challenge");

    rounds.push((l_point, r_point));

    // Fold a, b. (Standard fold, no structure to handle.)
    let new_a: Vec<C::ScalarExt> = a_L
        .iter()
        .zip(a_R.iter())
        .map(|(l, r)| *l * u + u_inv * *r)
        .collect();
    let new_b: Vec<C::ScalarExt> = b_L
        .iter()
        .zip(b_R.iter())
        .map(|(l, r)| *l * u_inv + u * *r)
        .collect();

    // Fold the generators. The new generator at index `idx`:
    //   chunk = idx / N (in [0, K/2))
    //   pos = idx % N
    //   G_new[idx] = u_inv · G_L[idx] + u · G_R[idx]
    //              = u_inv · γ_chunk · G[pos] + u · γ_{chunk + K/2} · G[pos]
    //              = (u_inv · γ_chunk + u · γ_{chunk + K/2}) · G[pos]
    //
    // So after round 0, G_new has length K·N/2, and each position is
    // (some scalar) · G[pos % N]. We materialize this for round 1+.
    let mut new_g_proj: Vec<C::CurveExt> = Vec::with_capacity(half_total);
    for chunk in 0..k_half {
        let gamma_l = gammas[chunk];
        let gamma_r = gammas[chunk + k_half];
        let combined_scalar = u_inv * gamma_l + u * gamma_r;
        for pos in 0..n {
            new_g_proj.push(g_original[pos].to_curve() * combined_scalar);
        }
    }

    // Convert to affine for subsequent rounds.
    let mut new_g = vec![C::identity(); new_g_proj.len()];
    C::CurveExt::batch_normalize(&new_g_proj, &mut new_g);

    a = new_a;
    b = new_b;
    let mut g = new_g;

    // -------------------- Rounds 1 .. log₂(K·N)-1 (standard IPA) --------------------
    for _round in 1..k_rounds {
        let half = a.len() / 2;
        let (a_L, a_R) = a.split_at(half);
        let (b_L, b_R) = b.split_at(half);
        let (g_L, g_R) = g.split_at(half);

        let inner_lr = inner_product(a_L, b_R);
        let l_msm = best_multiexp(a_L, g_R);
        let l_point = (l_msm + aux.to_curve() * inner_lr).to_affine();

        let inner_rl = inner_product(a_R, b_L);
        let r_msm = best_multiexp(a_R, g_L);
        let r_point = (r_msm + aux.to_curve() * inner_rl).to_affine();

        transcript.absorb_point(&l_point);
        transcript.absorb_point(&r_point);
        let u: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
        let u_inv = u.invert().unwrap();

        rounds.push((l_point, r_point));

        let new_a: Vec<C::ScalarExt> = a_L
            .iter()
            .zip(a_R.iter())
            .map(|(l, r)| *l * u + u_inv * *r)
            .collect();
        let new_b: Vec<C::ScalarExt> = b_L
            .iter()
            .zip(b_R.iter())
            .map(|(l, r)| *l * u_inv + u * *r)
            .collect();
        let new_g_proj: Vec<C::CurveExt> = g_L
            .iter()
            .zip(g_R.iter())
            .map(|(l, r)| double_scalar_mul(u_inv, &l.to_curve(), u, &r.to_curve()))
            .collect();
        let mut new_g = vec![C::identity(); new_g_proj.len()];
        C::CurveExt::batch_normalize(&new_g_proj, &mut new_g);

        a = new_a;
        b = new_b;
        g = new_g;
    }

    debug_assert_eq!(a.len(), 1);
    IpaProof {
        rounds,
        a_final: a[0],
    }
}

fn inner_product<F: PrimeField>(a: &[F], b: &[F]) -> F {
    a.iter().zip(b.iter()).map(|(a, b)| *a * b).sum()
}

// =====================================================================
// Verifier
// =====================================================================

/// Inputs to the batched IPA verifier.
pub struct BatchedIpaVerifyInputs<'a, C: CurveAffine> {
    pub generators: &'a [C],
    pub aux: &'a C,
    pub b_chunks: Vec<Vec<C::ScalarExt>>,
    pub commits: Vec<C>,
    pub values: Vec<C::ScalarExt>,
}

/// Verify a batched IPA proof.
pub fn batched_ipa_verify<C: CurveAffine>(
    inputs: &BatchedIpaVerifyInputs<'_, C>,
    proof: &BatchedIpaProof<C>,
    transcript: &mut impl ROTrait<C::Base>,
) -> Result<(), VerifyError>
where
    C::Base: FromUniformBytes<64>,
{
    let k_chunks = inputs.b_chunks.len();
    let n = inputs.generators.len();
    let total_len = k_chunks * n;
    let k_rounds = total_len.trailing_zeros() as usize;

    if proof.inner.rounds.len() != k_rounds {
        return Err(VerifyError::OpeningFailed {
            error: format!(
                "wrong number of IPA rounds: expected {}, got {}",
                k_rounds,
                proof.inner.rounds.len()
            ),
        });
    }

    // ----------------------------------------------------------------
    // Phase 1: Mirror prover's absorption of commitments and values.
    // ----------------------------------------------------------------
    for commit in &inputs.commits {
        transcript.absorb_point(commit);
    }
    for value in &inputs.values {
        transcript.absorb_field(C::scalar_to_base(value).unwrap());
    }

    // ----------------------------------------------------------------
    // Phase 2: Derive γ_k.
    // ----------------------------------------------------------------
    let mut gammas = Vec::with_capacity(k_chunks);
    gammas.push(C::ScalarExt::ONE);
    for _ in 1..k_chunks {
        let g: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
        gammas.push(g);
    }

    // ----------------------------------------------------------------
    // Phase 3: Compute combined commitment and value.
    // ----------------------------------------------------------------
    let mut c_combined = C::CurveExt::identity();
    for (commit, gamma) in inputs.commits.iter().zip(gammas.iter()) {
        c_combined += commit.to_curve() * *gamma;
    }

    let v_combined: C::ScalarExt = inputs
        .values
        .iter()
        .zip(gammas.iter())
        .map(|(v, g)| *v * *g)
        .sum();

    // ----------------------------------------------------------------
    // Phase 4: Build b_combined (with γ weighting).
    // ----------------------------------------------------------------
    let mut b_combined = Vec::with_capacity(total_len);
    for (k, b) in inputs.b_chunks.iter().enumerate() {
        let gamma = gammas[k];
        b_combined.extend(b.iter().map(|bi| gamma * *bi));
    }

    // ----------------------------------------------------------------
    // Phase 5: Replay IPA rounds, derive challenges, build c_prime.
    // ----------------------------------------------------------------
    let mut c_prime = c_combined + inputs.aux.to_curve() * v_combined;

    let mut challenges = Vec::with_capacity(k_rounds);
    let mut challenges_inv = Vec::with_capacity(k_rounds);

    for (l, r) in &proof.inner.rounds {
        transcript.absorb_point(l);
        transcript.absorb_point(r);
        let u: C::ScalarExt = transcript.squeeze(NUM_CHALLENGE_BITS);
        let u_inv = u.invert().expect("nonzero challenge");
        challenges.push(u);
        challenges_inv.push(u_inv);

        let u_sq = u.square();
        let u_inv_sq = u_inv.square();
        c_prime += l.to_curve() * u_sq + r.to_curve() * u_inv_sq;
    }

    // ----------------------------------------------------------------
    // Phase 6: Compute b_final by folding b_combined with challenges.
    // ----------------------------------------------------------------
    let b_final = fold_with_challenges(&b_combined, &challenges);

    // ----------------------------------------------------------------
    // Phase 7: Compute G_final via the lifted-generator reduction.
    //
    // The s vector has length K·N. The verifier needs:
    //   G_final = <s, G_lifted>
    //           = Σ_pos G[pos] · (Σ_k γ_k · s[k·N + pos])
    //           = <s_reduced, G[..N]>
    //
    // where s_reduced[pos] = Σ_k γ_k · s[k·N + pos].
    //
    // Computing s of length K·N is O(K·N) field ops. Reducing to length N
    // is another O(K·N). Then ONE MSM over N original generators.
    // ----------------------------------------------------------------
    let s = compute_s(&challenges, &challenges_inv, total_len);

    let s_reduced: Vec<C::ScalarExt> = (0..n)
        .map(|pos| {
            (0..k_chunks)
                .map(|k| gammas[k] * s[k * n + pos])
                .sum::<C::ScalarExt>()
        })
        .collect();

    let g_final = best_multiexp(&s_reduced, inputs.generators);

    // ----------------------------------------------------------------
    // Phase 8: Final check.
    //   c_prime == a_final · G_final + (a_final · b_final) · U
    // ----------------------------------------------------------------
    let a_final = proof.inner.a_final;
    let expected = g_final * a_final + inputs.aux.to_curve() * (a_final * b_final);

    if c_prime.to_affine() == expected.to_affine() {
        Ok(())
    } else {
        Err(VerifyError::OpeningFailed {
            error: "batched IPA final check failed".into(),
        })
    }
}

/// Fold a vector by the given challenges. Same as IPA's b fold.
fn fold_with_challenges<F: PrimeField>(v: &[F], challenges: &[F]) -> F {
    let mut v = v.to_vec();
    for u in challenges {
        let half = v.len() / 2;
        let u_inv = u.invert().unwrap();
        let new_v: Vec<F> = v[..half]
            .iter()
            .zip(v[half..].iter())
            .map(|(l, r)| *l * u_inv + *r * *u)
            .collect();
        v = new_v;
    }
    debug_assert_eq!(v.len(), 1);
    v[0]
}

/// Compute s_i for i in 0..n via recursive doubling.
/// Matches the existing `compute_s` in ipa.rs.
fn compute_s<F: PrimeField>(challenges: &[F], challenges_inv: &[F], n: usize) -> Vec<F> {
    let k = challenges.len();
    debug_assert_eq!(1 << k, n);

    let mut s = vec![F::ONE; n];
    let mut half_size = 1;
    for j in (0..k).rev() {
        let u = challenges[j];
        let u_inv = challenges_inv[j];

        for i in 0..half_size {
            let lo = s[i];
            s[i] = lo * u_inv;
            s[i + half_size] = lo * u;
        }
        half_size *= 2;
    }
    s
}

// =====================================================================
// IPA Interface
// =====================================================================
/// Single IPA input for one chunk in one slot.
#[derive(Clone, Debug)]
pub struct ChunkIpaSlot<C: CurveAffine> {
    pub f: Vec<C::ScalarExt>,
    pub b: Vec<C::ScalarExt>,
    pub commit: C,
    pub value: C::ScalarExt,
}

/// Single IPA verify input for one chunk in one slot.
#[derive(Clone, Debug)]
pub struct ChunkIpaVerifyInput<C: CurveAffine> {
    pub b: Vec<C::ScalarExt>,
    pub commit: C,
    pub value: C::ScalarExt,
}

// =====================================================================
// Tests
// =====================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_proofs::halo2curves::bn256::{Fq, Fr, G1Affine};
    use rand::{rngs::OsRng, RngCore};
    use std::sync::Arc;

    use crate::{
        commitment::CommitmentKey,
        nifs::sangria::ipa::IpaParams,
        poseidon::{PoseidonRO, ROPair},
    };

    type RO = <PoseidonRO<5, 4> as ROPair<Fq>>::OffCircuit;

    fn fresh_transcript() -> RO {
        let constants = <RO as ROTrait<Fq>>::Constants::new(10, 60);
        <RO as ROTrait<Fq>>::new(constants)
    }

    fn setup_ck(n: usize) -> (Arc<CommitmentKey<G1Affine>>, IpaParams<G1Affine>) {
        let k = n.next_power_of_two().trailing_zeros() as usize;
        let ck = Arc::new(CommitmentKey::<G1Affine>::setup(k, b"batched-ipa-test"));
        let params = IpaParams::from_ck(&ck);
        (ck, params)
    }

    /// Build a random valid claim: pick f, b, compute v = <f, b>, C = <f, G>.
    fn random_claim(
        n: usize,
        generators: &[G1Affine],
    ) -> (Vec<Fr>, Vec<Fr>, Fr, G1Affine) {
        let mut rng = OsRng;
        let f: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
        let b: Vec<Fr> = (0..n).map(|_| Fr::from(rng.next_u64())).collect();
        let v: Fr = f.iter().zip(b.iter()).map(|(a, b)| *a * *b).sum();
        let c = best_multiexp(&f, generators).to_affine();
        (f, b, v, c)
    }

    fn run_test(k_chunks: usize, n: usize) {
        let (_ck, ipa_params) = setup_ck(n);
        let generators = &ipa_params.ck[..n];

        let claims: Vec<_> = (0..k_chunks)
            .map(|_| random_claim(n, generators))
            .collect();

        let f_chunks: Vec<_> = claims.iter().map(|c| c.0.clone()).collect();
        let b_chunks: Vec<_> = claims.iter().map(|c| c.1.clone()).collect();
        let values: Vec<_> = claims.iter().map(|c| c.2).collect();
        let commits: Vec<_> = claims.iter().map(|c| c.3).collect();

        let inputs = BatchedIpaInputs {
            generators,
            aux: &ipa_params.aux,
            f_chunks,
            b_chunks: b_chunks.clone(),
            commits: commits.clone(),
            values: values.clone(),
        };

        let mut prover_t = fresh_transcript();
        let proof = batched_ipa_prove(&inputs, &mut prover_t);

        let verify_inputs = BatchedIpaVerifyInputs {
            generators,
            aux: &ipa_params.aux,
            b_chunks,
            commits,
            values,
        };

        let mut verifier_t = fresh_transcript();
        let result = batched_ipa_verify(&verify_inputs, &proof, &mut verifier_t);

        assert!(result.is_ok(), "batched IPA failed for K={}, N={}: {:?}", k_chunks, n, result);
    }

    #[test]
    fn batched_ipa_k2_n4() {
        run_test(2, 4);
    }

    #[test]
    fn batched_ipa_k2_n16() {
        run_test(2, 16);
    }

    #[test]
    fn batched_ipa_k4_n8() {
        run_test(4, 8);
    }

    #[test]
    fn batched_ipa_k4_n64() {
        run_test(4, 64);
    }

    #[test]
    fn batched_ipa_k8_n16() {
        run_test(8, 16);
    }

    #[test]
    fn batched_ipa_rejects_wrong_value() {
        let k_chunks = 2;
        let n = 16;
        let (_ck, ipa_params) = setup_ck(n);
        let generators = &ipa_params.ck[..n];

        let claims: Vec<_> = (0..k_chunks).map(|_| random_claim(n, generators)).collect();
        let f_chunks: Vec<_> = claims.iter().map(|c| c.0.clone()).collect();
        let b_chunks: Vec<_> = claims.iter().map(|c| c.1.clone()).collect();
        let mut values: Vec<_> = claims.iter().map(|c| c.2).collect();
        let commits: Vec<_> = claims.iter().map(|c| c.3).collect();

        // Lie about the value for chunk 1.
        values[1] += Fr::ONE;

        let inputs = BatchedIpaInputs {
            generators,
            aux: &ipa_params.aux,
            f_chunks,
            b_chunks: b_chunks.clone(),
            commits: commits.clone(),
            values: values.clone(),
        };

        let mut prover_t = fresh_transcript();
        let proof = batched_ipa_prove(&inputs, &mut prover_t);

        let verify_inputs = BatchedIpaVerifyInputs {
            generators,
            aux: &ipa_params.aux,
            b_chunks,
            commits,
            values,
        };

        let mut verifier_t = fresh_transcript();
        let result = batched_ipa_verify(&verify_inputs, &proof, &mut verifier_t);

        assert!(result.is_err(), "wrong value should be rejected");
    }
}