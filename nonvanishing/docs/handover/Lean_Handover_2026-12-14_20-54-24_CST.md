# Nonvanishing: Lean formalization handover (sixth addendum)

**14 December 2026, 20:51–21:20 CST.** Continues the 20:39–21:05 addendum.

New on `main` (`58a1bc2`): `QuadraticTwists/ListCrossOpen.lean`, `listcross_open` (step 3 of the
plan: Laplace inversion of both weights and exchange of the F-series with the double integral
over ℝ²). Audit: 435 modules, 3764 public results, axiom union {propext, Classical.choice,
Quot.sound}. No new premise.

## Next: step 4, dominated convergence (TeX 3809–3828)

Target statement (suggested): for a sequence K_k → ∞, U_k = θ log K_k, characters ψ_k of level
N_k = q_iq_j ≤ K_k (nontrivial, nonexceptional as in `ratio_all`) with n_k = q_iq_j∏P ≤ K_k^{O(1)},

  U_k^{−2}·(listcross_open RHS)/𝒢(0,0)·L(1,ψ_k) → (∫_0^∞ h)².

Write the integrand after substituting `listcross_factorization` at s = (1+it)/U, v = (1+iu)/U:
ĥĥ · [ζ(1+s)ζ(1+v)/U²] · 𝓡 · [𝒢/𝒢(0,0)] with 𝓡 the ratio of (20.2). Pointwise limit
ĥ(z)ĥ(w)/(zw) (ζ(1+z/U)·z/U → 1, `ratio_all`, `gratio_bounds` with ‖s‖+‖v‖ → 0).
Majorant: |ζ(1+z/U)| ≤ 3U (`zeta_shift`), |𝓡| ≤ 2e^{48}(1+|z|+|w|)^{96} (`ratio_majorant`),
|𝒢/𝒢(0,0)| ≤ e^{32}J^{256}e^{1056ζ(3/2)} (`gratio_bounds`), and `lap_decay` with N large.
Caution: J ≍ log log K is unbounded, so plain dominated convergence with a k-independent
majorant does not apply to the 𝒢 factor; follow the manuscript's split at |z|+|w| = U^{1/2}:
inside, ‖s‖+‖v‖ ≤ U^{−1/2}·const so `gratio_bounds` gives a bounded factor tending to 1;
outside, lap_decay gives (1+|z|+|w|)^{−N} ≤ U^{−N/2}·…, which beats J^{256} ≪ (log log K)^{256}.
The limit (∫_0^∞h)² comes from `laplace_recip` applied twice (Fubini on ℝ²).
Also needed: ψ = χ_iχ_j as a Mathlib `DirichletCharacter ℂ (q_iq_j)` with ψ(p) = 0 for
p | q_iq_j — check `CharacterUnique`, `ProductPeriod` for existing constructions.

Step 5 (Hecke expansion with (20.1), H_i ∼ c_{Q_i}U, `Exceptions.Estimates`) is unchanged.
