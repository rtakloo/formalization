# Nonvanishing: Lean formalization handover

**Session of 14 December 2026, 16:53–17:55 CST (Chicago).** This continues `Lean_Handover_2026-12-14_16-53-37_CST.md`. Manuscript: Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, 18:02 CST, SHA-256 `0df8d62c4ac05a088b90b023aab2f1190eb265af470ef0161aa775663ab456d9` (rechecked this session).

## Repository state

| Commit on `main` | Content | Review status |
|---|---|---|
| `153a5bd7390438785f3d3c4ea46c1e0d765227cc` | Last commit before this session | Previously reviewed |
| `d644e131041edb6287f06f8d5686b11b7c345d75` | §20.1 reconciliation. The five Product modules and their companion files from the 13:32 checkpoint, byte-identical. ProductEstimate blob `3b6702c0…` | **Pushed before the review rule. Awaiting author review.** |
| `6578bbe25306a13a486748d047f97bcd5374f7ad` | §20.2: `QuadraticTwists/DirichletRatio.lean`, (20.2) | **Pushed before the review rule. Awaiting author review.** |

This handover and the `External.md` clarification are on branch `review/2026-12-14-handover`, not on `main`. **From now on new proofs go to review branches, not to `main`, until the author has reviewed them.**

[certain] Verification at `6578bbe` used Lean 4.19.0, Lake 5.0.0-6caaee8 and Mathlib `c44e0c8`. `bash check.sh --record` passed: 425 modules, 3,639 indexed public results, 6,369 theorem declarations, transitive axiom union {propext, Classical.choice, Quot.sound}. `tools/coverage.py`, `tools/index.py --check`, `sha256sum -c SHA256SUMS` and `verification/DirichletRatio_2026-12-14_17-39-13_CST.lean` (log: `verification/dirichlet-ratio.log`) also passed. No sorry, admit or project axiom.

Environment notes: `release.lean-lang.org` is blocked here. The toolchain was taken from the GitHub release `lean-4.19.0-linux.tar.zst` and linked with `elan toolchain link`. `lakecache.blob.core.windows.net` was allowed by the user and `lake exe cache get` works.

## Claim register

Unchanged: 20 relative, 6 conditional, 5 partial, 7 open. Theorem 20.1 stays **Conditional**. Its notes now record that (20.2) is proved from the explicit `Hadamard` input.

## New open trust assumption: `Exceptions.Ratio.Hadamard`

**Status: explicit premise, not instantiated in Lean.** Everything proved for (20.2) is conditional on `Hadamard C` for some C. Mathlib at this version has no Hadamard factorization for Dirichlet L-functions [likely].

```lean
structure Hadamard (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  spec : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
    ∃ (ι : Type) (ρ : ι → ℂ),
      (∀ i, LFunction χ (ρ i) = 0 ∧ (ρ i).re ≤ 1) ∧
      (∀ β : ℝ, 1 < β → β ≤ 2 →
        ‖logDeriv (LFunction χ) β‖ ≤ 1/(β-1) + C ∧
        ∃ g : ℝ, |g| ≤ C ∧ HasSum (fun i => (((β:ℂ) - ρ i)⁻¹).re)
          ((logDeriv (LFunction χ) β).re + Real.log (N/π)/2 + g)) ∧
      (∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 → LFunction χ s ≠ 0 →
        ∃ G : ℂ, ‖G‖ ≤ C ∧
          deriv (logDeriv (LFunction χ)) s = -(∑' i, ((s - ρ i)^2)⁻¹) + G)
```

Source: Davenport, *Multiplicative Number Theory*, Ch. 12, eqs. (17)–(18), p. 83 (3rd ed.). The locator is confirmed by a secondary source (arXiv:2001.02405, §2). For primitive χ mod q, a = (1−χ(−1))/2:

    L'/L(s,χ) = −½ log(q/π) − ½ Γ'/Γ((s+a)/2) + B(χ) + Σ_ρ (1/(s−ρ) + 1/ρ),   Re B(χ) = −Σ_ρ Re(1/ρ),

summed over the nontrivial zeros with multiplicity.

| Clause | Relation to Davenport | Why it holds for actual L-functions |
|---|---|---|
| `zeros` | Intended ρ: the nontrivial zeros with multiplicity, 0 < Re ρ < 1. Lean asks only that each ρᵢ is a zero with Re ≤ 1, not completeness. Completeness is implicit in the two identities. | Standard. |
| `real`, first part | Not in Ch. 12. Elementary: \|L'/L(β,χ)\| = \|Σ Λ(n)χ(n)n^{−β}\| ≤ −ζ'/ζ(β), and −ζ'/ζ(β) − 1/(β−1) is continuous on (1,2] with limit −γ at 1, hence bounded. | [certain] |
| `real`, HasSum | Real part of (17) at real β ∈ (1,2], using (18). The identity holds with g = ½ψ((β+a)/2) (ψ = digamma). Lean states it only on (1,2] and hides g behind \|g\| ≤ C. | (β+a)/2 ∈ (½, 3/2], where ψ is increasing with ψ(½) ≈ −1.9635 and ψ(3/2) ≈ 0.0365, so \|g\| < 1. Terms Re 1/(β−ρ) ≥ 0, so absolute and unconditional summation agree. [certain] |
| `second` | Not stated by Davenport. Termwise derivative of (17): (L'/L)'(s) = −Σ 1/(s−ρ)² − ¼ψ'((s+a)/2), restricted to ½ ≤ Re s ≤ 2, \|Im s\| ≤ 1, L(s) ≠ 0. G = −¼ψ'. | Σ(1/(s−ρ)+1/ρ) converges locally uniformly off the zeros, so termwise differentiation is valid, and Σ 1/\|s−ρ\|² < ∞. For w = (s+a)/2, Re w ≥ ¼ and ψ'(w) = Σ_{n≥0}(w+n)^{−2} (DLMF 5.15.1), so \|G\| ≤ ¼(16 + π²/6) < 4.5. [certain] |
| Range of χ | All primitive χ ≠ 1 of any modulus, complex-valued, as in Davenport. The paper needs only real ψ*. | — |
| Constant | One absolute C. Davenport's identity is exact. C bundles three χ-independent constants (digamma, trigamma, ζ). C = 10 suffices [likely]. | — |

**Conclusion [likely, high confidence]:** every clause is a restriction or a direct consequence of Davenport (17)–(18), together with elementary Dirichlet-series and digamma/trigamma bounds. The premise is not stronger than Davenport. The risk is a transcription error in a sign or normalization, which would make the premise false and the implication vacuous. The signs were derived by hand from (17) and checked against arXiv:2001.02405 and arXiv:1111.3305. An instance in Lean, or a second human check, would close this.

## The (20.2) endpoint

```lean
theorem ratio_uniform {C : ℝ} (hH : Hadamard C) {θ : ℝ} (hθ : 0 < θ)
    {N : ℕ → ℕ} [∀ k, NeZero (N k)] (χ : ∀ k, DirichletCharacter ℂ (N k))
    (h1 : ∀ k, χ k ≠ 1) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ K k)
    (hfree : ∀ᶠ k in atTop, ∀ s : ℂ, ‖s - 1‖ ≤ radius θ (K k) (t k) →
      LFunction (χ k).primitiveCharacter s ≠ 0)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → ‖z‖ ≤ M → ‖w‖ ≤ M →
      ‖LFunction (χ k) 1 * LFunction (χ k) (1 + (z+w)/((θ*Real.log (K k) : ℝ) : ℂ)) /
        (LFunction (χ k) (1 + z/((θ*Real.log (K k) : ℝ) : ℂ)) *
          LFunction (χ k) (1 + w/((θ*Real.log (K k) : ℝ) : ℂ))) - 1‖ ≤ ε
```

with `radius θ K t = √(log t)/(θ log K)` (`Exceptions.R`, `Exceptions.radius`).

Paper (TeX 3695–3700): for nonexceptional pairs, uniformly for z, w in compact subsets of Re z = Re w = 1, R(z,w) = L(1,ψ)L(1+(z+w)/U,ψ)/(L(1+z/U,ψ)L(1+w/U,ψ)) = 1+o(1), where U = θ log K and 0 < θ < 1/4 − δ/2.

**Nonexceptional.** Paper (TeX 3678–3681): a pair i ≠ j is exceptional if ψ* has an L-zero in \|s−1\| ≤ R/U, R = √(log t). In Lean, the hypothesis `hfree` says Mathlib's `LFunction (χ k).primitiveCharacter` has no zero in the closed disk of radius `radius θ (K k) (t k)` = R/U.

Differences, and what remains before downstream use:
1. *Stronger in Lean:* the closed right half-plane rather than the line Re = 1, and any θ > 0.
2. *Per sequence, not per K:* Lean quantifies over one character per index k. The paper's "uniformly over all nonexceptional pairs of the K-th list" follows because the proof's threshold depends only on (C, θ, M, ε, K, t). **That corollary is not yet a Lean theorem.** State and prove it before §20.4.
3. *Instantiation:* ψ = χ_{D_i}χ_{D_j} has not been built as a Mathlib `DirichletCharacter`, and N ≤ K is not yet derived from `product_range`. Also, `Exceptions.disk` uses the abstract `Zeros.zero`. The equivalence with "no zero of `LFunction ψ*` in the disk" has to be part of the §20.4 instantiation of `Zeros`.
4. *Weaker intermediate bound:* the omitted Euler factors are bounded by 4 log N ≤ 4 log K, not by the paper's O((1+log log K)²). Both are o(U²).

## Downstream use of the omitted-Euler-factor bound

[likely, from reading TeX 3724–3874 and 3887–4088]

- **(20.3) `ratiosize`:** compares Euler logarithms along vertical lines over all primes, and uses \|R(1,1)\| bounded, which `ratio_uniform` gives with z = w = 1. It does not use the (log L)'' bound of the omitted factors. **O(log K) is not an obstacle.**
- **§20.3 (20.4) `listcross`:** uses (20.2) and (20.3) as black boxes. Separately, it needs 𝒢(s,v)/𝒢(0,0) to be bounded by (1+B)^C and to tend to 1 on \|s\|+\|v\| ≤ U^{−1/2}. That requires log log-type bounds Σ_{p\|q_iq_j} 1/p ≪ log(1+B) and Σ_{p\|q_iq_j} (log p)/p ≪ 1+B, a **different quantity**. An O(log K) substitute would fail there, since U^{−1/2}·log K does not tend to 0. These Mertens-type bounds must be proved in §20.3 (cf. the proof of (8.1)).
- **§20.4 (proof of Theorem 20.1):** applies (20.4) and the smoothing comparison. It does not use the bound.
- **Outside the question, Theorem 20.3 (`movingpair`):** needs Σ_{p\|q_1q_2} log p/(p−1) ≪ 1+B_0 to get L(s,ψ)/L(1,ψ) → 1 on \|s−1\| ≤ C/log K. An O(log K) bound would fail there too.

So no later step reuses the weaker estimate proved here. Two later steps need sharper estimates of related prime sums.

## Next work, in order (not started)

1. Author review of `d644e13` and `6578bbe`, and of the `Hadamard` premise.
2. The per-K uniform corollary of `ratio_uniform` (item 2 above).
3. (20.3): the whole-line majorant via `DirichletCharacter.LSeries_eulerProduct_exp_log` and `Sieve.PrimeEstimates`, with polynomial exponent from Mertens sums in log-dyadic blocks. **Not started, by instruction.**
4. §20.3: the Mertens-type bounds for 𝒢, the Mellin inversion and dominated convergence for (20.4).
5. §20.4: instantiate `Zeros` and `Products` with Mathlib characters and Kronecker symbols, and build `Exceptions.Estimates`.
6. Remaining tracks as in the previous handover: §4, §§20.5–20.6, §21, §§22–30.

## Commit discipline

Work in a fresh clone. Build changed modules, then run `python3 tools/index.py`, `bash check.sh --record`, `python3 tools/coverage.py`, `python3 tools/index.py --check` and `sha256sum -c SHA256SUMS`. Push to a `review/...` branch and report the SHA. Do not push to `main` without the author's approval.
