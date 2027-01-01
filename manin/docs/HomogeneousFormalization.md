# Formalization of the §13 measure conventions

Companion to [HomogeneousAudit.md](HomogeneousAudit.md), on branch `manin/2612-37749-claude-hom-audit`, based on bootstrap `4e5da2b`. Source: arXiv:2612.37749v1, §2 (measures) and §13.

**Proposition 13.1 stays open, and so does every register row named below.** The theorems here are statements about local fields and numbers. None is yet applied to the groups G, G_z or the orbit.

## Part A. Local measures and the discriminant (checked and independently reviewed)

K is a number field, d its discriminant, v a finite place, N(v) its norm, e the exponent of v in the different of 𝓞 K over ℤ, V_v = N(v)^(−e/2). All names have the prefix `hom_local_`. The theorems assume only what is shown: K a number field, a Borel structure on K_v, and, where a measure μ appears, that it is an additive Haar measure.

| Theorem | Statement | Module |
|---|---|---|
| `different_norm` | The norm of the different is the absolute discriminant | HomLocalDiscriminant |
| `discriminant_product` | ∏ over finite v of N(v)^e is the absolute discriminant | HomLocalProduct |
| `volume_product`, `volume_add` | ∏ V_v^n = \|d\|^(−n/2), and the factors for m and k multiply to the factor for m + k | HomLocalProduct |
| `convention` | \|d\|^(−n/2) ∏ c_v = ∏ V_v^n c_v, **if c_v = 1 for almost all v** | HomLocalProduct |
| `double_factor` | Using both factors agrees with using one only if n = 0 or \|d\| = 1 | HomLocalProduct |
| `ball_measure`, `normal_iff`, `normal_unique` | μ(O_v) μ(D_v⁻¹) = 1 exactly when μ(O_v) = V_v; there is exactly one such μ | HomLocalBall, HomLocalNormal |
| `character_apply`, `character_unique`, `character_product` | The character ψ_v is exp(2πi Tr a) on a in K integral at the other finite places; it is the only continuous one; the product over finite v is exp(2πi Tr a) | HomLocalCharacter, HomLocalGlobal |
| `annihilator` | The annihilator of π^(−m) O_v is π^(m−e) O_v | HomLocalCharacter |
| `self_dual_iff`, `self_dual_unique` | Fourier inversion holds for all locally constant compactly supported functions exactly when μ(O_v) = V_v; there is exactly one such μ | HomLocalSelfDual |
| `convention_hasProd`, `convention_tendsto`, `convention_pair` | The two conventions agree, with the same convergence, for infinite products along all finite sets of places, or along any family of finite sets that exhausts the places | HomLocalConvergent |
| `sl_product` | ∏ (1 − N(v)^(−2)) converges to some P > 0, and with the factors V_v^3 to \|d\|^(−3/2) P. The factors are not identified with volumes of SL₂(O_v) | HomLocalConvergent |
| `real_self_dual_iff`, `complex_self_dual_iff` | For exp(−2πi Tr), inversion on continuous integrable functions with integrable transform holds exactly for Lebesgue measure on ℝ and twice planar measure on ℂ | HomLocalArch |
| `arch_product`, `total_product` | The archimedean characters multiply to exp(−2πi Tr a) on K, and the product over all places is 1 | HomLocalSign |
| `infinity_covolume` | With Lebesgue measure at real places and twice planar measure at complex places, 𝓞 K has covolume \|d\|^(1/2) | HomLocalInfinity |
| `volume_one` | That covolume times ∏ V_v is 1. This is a numerical identity, not a statement about the adele quotient | HomLocalInfinity |

Supporting lemmas are in HomLocalDual, HomLocalApprox and HomLocalFourier.

### What Part A leaves open

1. **Local trace.** ψ_v is characterized by its values on K, but is not identified with the standard character of ℚ_p composed with the trace from K_v to ℚ_p.
2. **Product measure at infinity.** The two archimedean theorems are about ℝ and ℂ. No lemma transports them to `homLocalInfinityMeasure` or to Mathlib's completions at infinite places; the factors agree by definition.
3. **Adelic measures.** There is no self-dual measure on the adeles and no vol(𝔸/F) = 1.
4. **Measures on the groups.** There is no |ω|_v on G, G_z or the orbit, no identification of local factors with volumes, no convergence factors L_v(1,·), and no Tamagawa measure, τ(𝔾_m) = 1 or τ(G_z).
5. **Character lattice.** da is not identified with Lebesgue measure for the integral character lattice.

Consequently `hom-measure-normalization` is supported in part but not discharged. The rows `hom-right-haar-data`, `hom-period-model`, `hom-unfold-data`, `hom-unfold-application` and `hom-covers` are untouched by Part A.

### Sources

- arXiv:2612.37749v1, §2 and the proof of Proposition 13.1: self-dual local measures, twice planar measure at complex places.
- T. Kaletha, Appendix B, Definition B.0.7 and Example B.0.8 (pp. 132–137, read in extracted text). Read literally, the definition uses self-dual measures and the explicit factor |Δ|^(−dim/2), and the example gives O_v self-dual volume 1 at every finite place. `self_dual_iff` shows that the volume is N(v)^(−e/2), which differs from 1 when v is ramified, and `double_factor` shows the effect of using both. This is our reading of the source; the source itself is not formalized.
- Weil, Ono and the other Tamagawa number references were not consulted for Part A.

### Checks

- Author: Formalizer A (Opus). Reviewer: a separate Opus agent that wrote none of the proofs and had fixed its expected statements before seeing them. Both were directed by the same lead session.
- The reviewer reran `lean -j1 Manin/HomLocal<X>.lean` (Lean 4.19.0, pinned Mathlib) on each of the fourteen files: exit 0, no warnings. `HomLocalDiscriminant` was rechecked after a docstring correction.
- `#print axioms`, run by the reviewer on 42 declarations and by the author on every theorem: only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide` in the files.
- HomLocalConvergent, HomLocalArch and HomLocalSign were written to answer two findings of the first review (products not equal to 1 almost everywhere, and the archimedean factor taken as a definition). The reviewer considers both resolved.
- **Not run:** `lake build`, `Audit.lean` and `check.py`. The modules are not imported in `Manin.lean` or registered in `Dependencies.tsv`, because those are shared files. `check.py` will report this until the integrator adds them.

### Proposed for the integrator

Import lines for `Manin.lean`: `Manin.HomLocal` followed by Approx, Arch, Ball, Character, Convergent, Discriminant, Dual, Fourier, Global, Infinity, Normal, Product, SelfDual, Sign. Each public theorem needs a register row. `hom-measure-normalization` should keep status `open`, and may list `different_norm`, `volume_product`, `self_dual_iff`, `self_dual_unique`, `infinity_covolume` and `volume_one` as partial inputs.

## Part B. Right-Haar disintegration (checked and independently reviewed)

The premise `hd` of `hom_apply_nonneg` and `hom_apply_integral` is derived from equation (13.5) and the hypotheses listed below. **Equation (13.5) is assumed, not proved.** H stands for G_z(𝔸), G for G(𝔸), ι: H → G, L: H → A for the logarithm map, Γ for G_z(F) inside ker L, Y for the orbit. All names have the prefix `hom_haar_`.

| Theorem | Statement | Module |
|---|---|---|
| `right_invariant` | The image of da × dk under (r,k) ↦ k t(r) is right invariant on H. The order matters: t(r) k gives left Haar measure | HomHaarKernel |
| `normalize`, `kernel_unique`, `section`, `kernel_exists_unique` | For given da and right Haar measure on H there is exactly one compatible kernel measure, independent of the section t | HomHaarUnique, HomHaarExist |
| `domain_stabilizer`, `domain_group` | A fundamental domain D for left Γ on ker L gives fundamental domains on H and on G | HomHaarDomain |
| `orbit_apply` and the equivalence `homHaarOrbit` | Y × H ≃ G, (u,x) ↦ ι(x)σ(u), for a measurable section σ | HomHaarOrbit |
| `lperiod_lift`, `period_lift`, `lperiod_quotient` | The period does not depend on the lift, and is the period on Γ\ker L (the last one for nonnegative tests) | HomHaarPeriod |
| `disintegration` | (13.5) implies `hd` for dg restricted to the fundamental domain | HomHaarUnfold |
| `formula_nonneg`, `formula_integral` | (13.4) on any fundamental domain F of Γ in G, with τ = μ_K(D) | HomHaarFormula |
| `density_forced` | Left ι(H)-invariance of dg and the modulus law force the form of (13.5) for some ν. ν is not identified | HomHaarForced |
| `modulus`, `kernel_unimodular` | Conversely, (13.5) and left invariance of dg give the modulus law, and left Γ-invariance of the kernel measure | HomHaarModulus |
| `borel_right`, `borel_left`, `borel_row` | Real Borel of SL₂: the pushforward of right Haar measure by diag(c, c⁻¹) has factor c⁻² | HomHaarSign |

### Hypotheses that remain before Proposition 13.1

| Hypothesis | Manuscript step | Status |
|---|---|---|
| dg = e^h (ν × d_r h), constant 1 (`HomHaarDensity`) | (13.5) | open; the main analytic input, for the actual groups and local densities |
| ν is the metric measure (2.3) | proof of 13.1 | open |
| μ_K(D) = τ(G_z), with da the measure of the integral character lattice | (13.4) | open. The density is unchanged when ν is multiplied by c and d_r h by 1/c, so τ has this meaning only after all measures are fixed |
| D measurable, fundamental for left Γ on ker L, finite mass | finiteness of the volume of [G_z]¹ | open |
| Measurable sections σ of the orbit map and t of L; Y standard Borel | Step 1; L onto | open |
| Fibers of y are the left ι(H)-cosets; ι injective and measurable | orbit map | open for the adelic groups |
| a(ι(x)g) = a(g) − L(x) | (13.2) | abstract algebra in HomShift; adelic instance open |
| h = κ∘λ_z measurable and Γ-invariant; Γ countable, in ker L | product formula | open |
| Ψ measurable and left Γ-invariant | statement of 13.1 | should be stated in the manuscript |

Only right invariance of d_r h is assumed. Assuming both invariances would exclude Borel stabilizers.

Premises of [HomogeneousAudit.md](HomogeneousAudit.md): P1 is reduced to (13.5) and the domain D; P2, the measurability statements in P4, the probability law in P5 and the right invariance in P6 are derived; P3, P7, P8 and the value of τ are open. All register rows keep status `open`.

### Checks for Part B

- Author: Formalizer B (Opus). Reviewer: the separate Opus agent of Part A, which fixed its expected statements before reading the files.
- The reviewer reran the Lean check on each of the eleven files: exit 0, no warnings; 24 axiom prints show only `propext`, `Classical.choice`, `Quot.sound`.
- The reviewer built a model in Lean, outside the repository: H the ax+b group, proved nonunimodular, G = H × H, Γ ≅ ℤ, L nonzero, τ = 1. Both formula theorems apply to it, so the hypotheses can hold together and the modulus direction is tested. G is not unimodular there, so it is not a model of SL₂.
- **Not run:** `lake build`, `Audit.lean`, `check.py`.
- Reviewer's remarks, none affecting correctness: `density_forced` gives an s-finite ν while `modulus` needs a σ-finite nonzero one, so they do not chain; HomHaarSign is not connected to `HomHaarDensity`; the quotient form of the period is only for nonnegative tests; in HomHaarModulus "scales" means pushforward; the header of HomHaarDomain mentions finite mass, which that file does not use.

Proposed import lines: `Manin.HomHaar` followed by Domain, Exist, Forced, Formula, Kernel, Modulus, Orbit, Period, Sign, Unfold, Unique. `hom-right-haar-data` stays `open` and may list `disintegration`, `formula_nonneg`, `formula_integral` and `kernel_exists_unique` as partial inputs.

## Part C. One combined theorem (checked and independently reviewed)

`Manin/HomHaarCombined.lean` states (13.4) with everything that Part B supplies already filled in: the coordinates of the orbit, the normalized kernel measure `homHaarKernel`, its left Γ-invariance, and τ ≠ 0.

| Theorem (prefix `hom_haar_`) | Statement |
|---|---|
| `kernel_spec`, `kernel_eq` | `homHaarKernel` is the one right-invariant kernel measure, finite on compact sets, compatible with da and d_r h |
| `combined_nonneg`, `combined_integral` | (13.4) for nonnegative and for absolutely integrable complex tests |
| `combined_real`, `combined_complex` | The same with the repository's `homPeriod`, which takes real tests; complex tests use real and imaginary parts |
| `combined_domain` | A fundamental domain F of Γ in G exists, given D |
| `model` | An instance with every hypothesis proved: H = ℝ², L the first coordinate, Γ = ℤ, infinite orbit, τ = 1 |

The setting is: G Polish; H Polish and locally compact; Y standard Borel; A locally compact, second countable and Hausdorff. The reviewer judges this suitable for adelic points, but no adelic instance is proved.

The hypotheses that remain are those of Part B. Equation (13.5) is still assumed, and left Γ-invariance of dg is assumed in place of left invariance of the kernel measure.

Review: the same reviewer as Parts A and B; Lean check exit 0 with no warnings; 13 axiom prints with only `propext`, `Classical.choice`, `Quot.sound`. Notes: `model` is abelian, so it does not test the modulus, the order k t(r), the side of the quotient, or an exponent that varies along H. The reviewer's ax+b model tests these for `formula_nonneg` and `formula_integral`, but not for the combined theorems; `HomHaarAffine` (Part D) does so for `combined_nonneg`. `homHaarKernel` takes the section t as an argument; that it does not depend on t follows from `section` and uniqueness but is not stated as a lemma.

Proposed import line: `Manin.HomHaarCombined`.

## Part D. A nonunimodular example (checked and independently reviewed)

`Manin/HomHaarAffine.lean` applies `hom_haar_combined_nonneg` to the stabilizer H of maps x ↦ e^r x + b, with L = r, Γ the integer translations, D = [0,1), d_r h = dr db and G = H × ℝ². The measure dg is the image of d_r h under inversion, times area, so its definition does not mention the exponent h.

| Theorem (prefix `hom_haar_`) | Statement |
|---|---|
| `aff_right` (an instance), `aff_not_left` | dr db is right invariant and not left invariant |
| `aff_density` | (13.5) holds with h = −L |
| `aff_modulus` | The pushforward of d_r h under left translation by x is e^(−L(x)) d_r h |
| `aff_opposite` | (13.5) is false for the same measures with h = +L |
| `affine_model` | Every hypothesis of `combined_nonneg` holds, τ = 1, and (13.4) follows |

Review: the same reviewer, who compared it with an independent ax+b model; Lean check exit 0 with no warnings; 10 axiom prints with only `propext`, `Classical.choice`, `Quot.sound`. Two docstrings were reworded after the review, and the file was rechecked. Not tested: a unimodular G, a noncommutative kernel (so Γ\ker L against ker L/Γ), an exponent that varies on the orbit, τ ≠ 1, and complex tests. The example is real, not adelic.

Proposed import line: `Manin.HomHaarAffine`.
