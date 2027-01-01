# Audit of the homogeneous-space application, §§13–15

This report compares Proposition 13.1, Theorem 14.4 and Proposition 15.1 of [arXiv:2612.37749v1](https://arxiv.org/abs/2612.37749v1) with the Lean declarations and register rows on `manin/2612-37749-bootstrap` at `4e5da2b`. It is a review of statements and sources. It is not a Lean proof, and no Lean file was compiled for it. TeX lines refer to `Manin-tori.tex`.

**Who checked.** One reader, Claude Opus 5.6, the lead of `IndependentSemanticAudit.md`. That reader had already seen auditor F's notes on §§13–17 and the §13 entry of `LiteratureApplicabilityAudit.md`. The findings below were rechecked against the TeX, the Lean types and the sources named, but this is not a second independent reading of the manuscript.

## Result

1. **No manuscript result of §§13–15 is proved in Lean.** The `Hom*.lean` files prove measure-theoretic steps of Proposition 13.1 from a premise, `hd`, which is the right-Haar disintegration itself.
2. **No constant, sign or orientation error was found** in Proposition 13.1, in its Lean counterpart, or in the passage to (4.7).
3. **One source mismatch.** The cited Kaletha appendix, read literally, counts the discriminant twice (H-2). The manuscript's own convention is correct and was confirmed numerically.
4. **The register omits most inputs of Theorem 14.4 and Proposition 15.1** (H-6, H-7), and has no row for Lemma 13.3.

## Proposition 13.1

### What Lean proves

| Declaration | Content | Manuscript step |
|---|---|---|
| `hom_orbit_fiber`, `hom_fiber_iff`, `hom_has_lift` | The lifts g with z·g = y and a_z(g) = a form one left coset of ker L | (13.3), well-definedness |
| `hom_period_eq`, `hom_lperiod_eq`, `hom_period_integrable_iff`, `hom_period_bounded` | The period does not depend on the lift or the quotient section; bounded tests are integrable | (13.3) |
| `hom_character_shift`, `hom_character_map` | a ↦ a₀(y) − a preserves ν × da × π | Step 4, Jacobian one |
| `hom_density_cancel`, `hom_density_shift` | exp(h) cancels exp(−h) | Step 4 |
| `hom_apply_nonneg`, `hom_apply_integral` | (13.4), **given `hd`** | Conclusion |

### What Lean assumes

Write K = G_z(𝔸)¹ and Γ = G_z(F). Each line is a hypothesis of `hom_apply_*` or of the period lemmas and must be supplied for the actual groups.

| # | Hypothesis | Lean name | Content in the paper |
|---|---|---|---|
| P1 | dg = (τ·s₊(ν × da × π)) with density exp(h) | `hd` | (13.5) together with the first half of Step 4: smooth orbit map, local densities, convergence factors, disintegration over Log_z, quotient by Γ |
| P2 | b(s(y,r,q)) = (y, a₀(y) − r) | `he` | (13.2) for g = k t_r σ_z(y) |
| P3 | h is measurable; nothing says h = κ∘λ_z | `hh` | Step 2, h_z = κ(λ_z) |
| P4 | s, a₀, b are measurable, and s is defined at every y of the base | `hs`, `ha`, `hb` | Step 1. The base must be Ω_z itself |
| P5 | π is a probability measure; τ is an unconstrained number | instance, `τ` | [G_z]¹ has finite mass, equal to τ(G_z) |
| P6 | Right translation by K preserves π | `hπ`, `hT` | K is unimodular |
| P7 | Ψ is invariant under Γ, and Γ ≤ ker L | `hΨ`, type of `Γ` | Ψ on [G]; product formula |
| P8 | Stabilizer and shift relations | `hstab`, `hs` in `HomPeriod` | (13.2) |
| P9 | L is onto, orbit map is onto the base | `hL`, `hY` | §13, "onto as is seen on a split torus at infinity" |
| P10 | `da` is translation and reflection invariant; its scale is free | instances | da dual to X*_F(G_z) |

### Findings

**H-1. `hd` contains the mathematical content of Proposition 13.1** (major). Once `hd` is granted, what remains is cancellation, a shift and Fubini. In `hd` only the product of ν, da and τ matters, so a wrong constant in one can be hidden in another. *Obligation:* prove `hd` from a right Haar measure on G_z(𝔸), an orbit section and a local density identity. Steps B1–B4 below do this. The rows `hom-right-haar-data` and `hom-unfold-data` correctly say that this is open.

**H-2. The discriminant convention of the cited source must be corrected before use** (major, citation). The manuscript takes self-dual dx_v, so vol(𝔬_v) = N(𝔡_v)^(−1/2), and adds no discriminant factor (TeX 1163–1177). Kaletha, Appendix B, p. 133, also takes self-dual dx_v. His Definition B.0.7, p. 136, then multiplies by |Δ_F|^(−dim(G)/2), and Example B.0.8, p. 137, says that the self-dual measure gives 𝔬_v volume 1. That is false where v ramifies. Together these count the discriminant twice, and then τ(𝔾_m) = |Δ_F|^(−1/2) instead of 1.
- *Numerical check.* With the factor counted once, τ(𝔾_m) = 1.0000 for d_F = −4, −3, −20, 5, 8. Counted twice it is 0.500, 0.577, 0.224, 0.447, 0.354.
- *Obligation:* use Theorems B.0.1–B.0.5 with local measures of mass one on 𝔬_v and the explicit factor, or with self-dual measures and no factor. Record which. Lean steps A1–A4 below prove that the two agree.

**H-3. Left and right Haar measures** (note). Kaletha builds dg from left translations, and the manuscript uses right Haar measure on G_z(𝔸). For nonreductive G_z these differ. They induce the same measure on K: inversion exchanges them, preserves dx on ℝ^s, and preserves Haar measure on the unimodular group K. So the mass is τ(G_z) in both. This one-line argument is needed and is not in the text.

**H-4. The type `G` of `HomApply` must be the quotient Γ\G(𝔸) or a fundamental domain** (major for the application). If `G` is taken to be G(𝔸) with its full Haar measure, `hd` is false whenever K is not compact: for h = κ∘λ_z the right side gives each fiber of (y,a) finite mass, and the left side does not. `docs/Orbits.md` says this in words, but the Lean type does not enforce it. `HomPeriod` uses `G` for the group, so the two files cannot be joined by setting the two `G` equal.

**H-5. No Lean link between `homPeriod` and the inner integral of `hom_apply_*`** (minor). One needs s((y,r),q) = [k_q t_r σ_z(y)] and then a_z(t_{a₀(y)−a} σ_z(y)) = a. This is row `hom-period-model`, and it is elementary.

### Checked and found consistent

- *Orientation.* Right action on U; fibers are left cosets of G_z; Γ acts on the left; the measure on [G_z]¹ is right invariant. Lean has `T k (q h) = q (h*k)`, the same.
- *Sign of (13.2).* e·(hg) = χ(h)(e·g) and the height is −Σ log, so λ_z(hg) = λ_z(g) − Log_z(h). Lean: `a (ι h * g) = a g - L h`.
- *Sign of (13.5).* For B\SL₂ right Haar measure scales by |c|² under left multiplication by diag(c, c⁻¹), and exp(h_z) by |c|⁻². Lean has exp(+h) in `hd`.
- *Convergence factors.* dh carries ρ⁻¹∏L_v(1), and ν carries ρ∏L_v(1)⁻¹ with the same module P_U (2.3). They cancel, since G has no characters.
- *Dimension count.* dim G = dim G_z + dim U, so the discriminant exponents add up and no extra factor remains.
- *Global constant.* For G = SL₂ and H = B, comparing the known volume of SL₂(𝔬)\SL₂(F_∞) with (13.4) for Ψ = 1 forces the mass of the metric measure on ℙ¹(F_∞). Over ℚ it gives 3.14159 and the metric measure has mass π. Over ℚ(i) and ℚ(√−3) it gives 6.28319, against 2π. Dropping the discriminant factor gives 0.785 and 1.209, and doubling it gives 50.3 and 32.6. The hyperbolic volumes 0.3053219 and 0.1691569 were used as known values. This tests τ(H) = 1, the sign, the metric density and the discriminant together, in one nonreductive example.

## Theorem 14.4

**Lean.** No declaration. Row `h-period-equi` is open and requires only `hom-unfold-application`.

**H-6. The requirements of `h-period-equi` are wrong in both directions** (major, register). Theorem 14.4 does not use the integral identity of Proposition 13.1. It needs only the definition and well-definedness of the period, that is `hom-period-model`. It does need the following, none of which has a row:

| Input | Where used | Kind |
|---|---|---|
| dim V^L = 1, line bundles L_V effective and nonzero (Lemma 14.1) | Step 1 | paper |
| Nondivergence at fixed level (Lemma 14.3) | Step 2 | paper, from the next line |
| Gorodnik–Oh Theorem 7.2, for polynomial maps into **one** local factor G(K_v) | Lemma 14.3 | literature |
| Strong approximation away from v_* | Lemma 14.3, Step 2 | literature |
| One-parameter unipotents with normal generation (Gorodnik–Oh Lemma 6.5 and its proof) | Step 2 | literature |
| Northcott for rational lines, product formula | Step 2 | literature |
| Gorodnik–Oh Theorem 1.7(2) | Step 3 | literature |
| Averaging from [L̃_i] to [G_{z_i}]¹ | end of Step 3 | paper |

**Hypotheses of Gorodnik–Oh Theorem 1.7, read at [arXiv:0803.1996v3](https://arxiv.org/abs/0803.1996v3), pp. 7–8, against their use**

| Source | Use | Agreement |
|---|---|---|
| ∩ I_{L_i} ≠ ∅: one place strongly isotropic for all L_i | fixed v_*, assumed in 14.4 | yes |
| g_i ∈ G(K)π(G̃(𝔸)) | automatic, G simply connected | yes |
| (2) starts from a weak limit **in P(X)** | tightness is proved first, in Step 2 | yes; part (1) is not available, since it needs anisotropic centralizers |
| The limit is described for each finite level W_f, with M₀ and g depending on it | TeX says so | yes |
| "M is semisimple" needs anisotropic centralizers | not used | yes |
| δ_i h_i g_i → g with h_i ∈ π(L̃_i(𝔸)) | used for the bounded vector | yes |

**Quantifiers to keep in a Lean statement**
- v_* is fixed before the sequence. In Corollary 14.6 it depends on ε and not on the index.
- C_ε depends on ε and the level, not on (i, h). The radius T may depend on (i, h). Fatou is applied at fixed i.
- The conclusion for the full period is uniform in h ∈ G_{z_i}(𝔸)¹, because the sequence g_i may be replaced by h_i g_i.
- Theorem 14.4 is about sequences, and (4.7) uses the filter `deepFilter C`. Passing between them needs `deepFilter C` to be countably generated. This follows from finitely many generators of C, and the register does not mention it.

No mismatch with the manuscript was found here.

## Proposition 15.1 and the counting criterion

**Target in Lean.** `BumpError F (deepFilter C) id (comparisonMean H)` for a `SmoothingFamily F`, used by `movingFormula4_of_adelicComparison`, and by `commonLimits_of_adelicComparison` after restriction to compact directions (`tendsto_deepFilter_of_compact`).

**The bridge, with each link's status**

| Link | Manuscript | Lean |
|---|---|---|
| ∫ transported sum dμ = Σ_z ∫_{Γ_z\G(𝔸)} I_z Ψ dg | (13.8) | none. `integral_transportedSum_group` is for case (G) only |
| Insert (13.4) | (15.1) | `hom_apply_*`, given `hd` |
| Σ_z τ(G_z) 1_{Ω_z} = Σ_{Br_U} e_b | Lemma 13.3 | none, **no row** |
| Replace periods by 1 | Corollary 14.6 | none, **no row** |
| Classes outside Br_X contribute o(1) | Proposition 3.1 | row `volume-ramified`, open |
| Σ_{Br_X} e_b = β·1 | Lemma 2.1 | `sum_integral_brauer_box`, checked given evaluations |
| ∫ψ((u,a) − t)da = ψ_D(u − t_D) | (4.4) | `heightMarginal`, same sign |
| Bounded smoothed sums | Lemma 4.2(1) | `SmoothedBound`, row `smooth`, open |

**H-7. `h-openperiod-application` omits inputs** (major, register). Its closure contains no row for Lemma 13.3 or Corollary 14.6, and it does not contain `adelic-data`, `family` or `smooth`. The last three are in the closure of `theorem2-H` by another path, so nothing says that in case (H) they must come from unfolding. The literature inputs for Lemma 13.3 are also missing: Colliot-Thélène–Xu, [arXiv:0712.1957v1](https://arxiv.org/abs/0712.1957v1), Proposition 2.10(ii), Theorems 3.2(ii) and 3.3; the vanishing of ker¹(F, G); and the mass formula of Sansuc and Kottwitz, Kaletha Theorems B.0.3–B.0.4.

**H-8. The Brauer sum needs evaluations on U(𝔸), not on X(𝔸)** (major). `AdelicData` has one finite group, acting by continuous functions on the compactification. That is Br_X. Lemma 13.3 sums over Br_U, whose other classes do not extend continuously. *Obligation:* a second finite group with measurable evaluations on `Y`, an injection of Br_X into it compatible with `ξ`, and `volume-ramified` stated for the complement.

**H-9. The measure `da` must be the same in both halves** (minor). `AdelicData` allows any Haar measure `da` with a compensating `index`. Proposition 13.1 fixes da dual to X*_F(G_z), and then `index` must be 1 (i_U = 1, TeX 4646). The identification of X*_F(G_z) with the lifted classes, for every z, is part of `lattice`.

**Quantifiers.** `BumpError` fixes the bump, φ and ψ, and then lets t escape. Proposition 15.1 claims the same. The bound in `SmoothedBound` is uniform in t for each fixed ψ, as in Lemma 4.2. No mismatch.

## Proposed Lean steps

Each step is a theorem with explicit hypotheses. None of them closes a paper row by itself.

**A. Local measures and the discriminant** (new files `HomLocal*.lean`)
- A1. ∏_v N(v)^(ord_v 𝔡) = |Δ_F| over the finite places.
- A2. Hence ∏_v N(𝔡_v)^(−n/2) = |Δ_F|^(−n/2), and the exponents add for dim G = dim G_z + dim U.
- A3. An additive Haar measure on F_v is self-dual for the trace character exactly when vol(𝔬_v) = N(𝔡_v)^(−1/2): vol(𝔬_v)·vol(𝔡_v⁻¹) = 1 and [𝔡_v⁻¹ : 𝔬_v] = N(𝔡_v).
- A4. Compatibility at infinity: with twice planar measure at complex places, the covolume of 𝔬_F is |Δ_F|^(1/2).

**B. Haar disintegration** (new files `HomHaar*.lean`)
- B1. If t is a measurable section of L : G_z(𝔸) → ℝ^s, then the image of da × dk under (r,k) ↦ k·t(r) is right invariant on G_z(𝔸).
- B2. Uniqueness of Haar measure: right Haar measure on G_z(𝔸) is that image, for exactly one normalization of dk. This is the definition of the measure on K, and so of τ.
- B3. Pass to Γ ≤ K with a measurable fundamental domain. This produces π, τ and the section s.
- B4. If left translation by h multiplies exp(h_z) by the inverse of the modulus of right Haar measure, and dg = exp(h_z)·(ν × d_r h) in the coordinates g = h σ_z(y), then `hd` holds on the fundamental domain. Combine with `hom_apply_*`.

**Remaining after A and B:** the local density identity of Step 2 and the section of Step 1 for the actual varieties; the identification h = κ∘λ_z; the value τ(G_z); convergence of the restricted products. Then Lemma 13.3, §14 and the bridge.

**Proposed register changes** (not made here): require `hom-period-model` in place of `hom-unfold-application` for `h-period-equi`, and add rows for the inputs listed under H-6; add rows for Lemma 13.3 and Corollary 14.6 and require them, with `adelic-data` and `smooth`, in `h-openperiod-application`.

## Sources read

- Kaletha, [Appendix B](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf#page=132), pp. 132–137, text extracted from the PDF.
- Gorodnik–Oh, arXiv:0803.1996v3, Definition 1.6, Theorem 1.7, Lemma 6.5 (statement and start of proof), §7.3 and Theorem 7.2.
- Colliot-Thélène–Xu, arXiv:0712.1957v1, Proposition 2.10, Theorems 3.2 and 3.3.

**Not read:** Lai, Ono, Weil, Sansuc, Kottwitz and Chernousov; the proofs of the Gorodnik–Oh theorems; the published versions of the two arXiv papers.
