# The unfolded identity (15.1) for the smoothed sums

Issue: [rtakloo/formalization#33](https://github.com/rtakloo/formalization/issues/33). Lean file: [HomSmoothedUnfolding.lean](../Manin/HomSmoothedUnfolding.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. The obligations are those listed in `IpadHomApplicationAudit.md` at `b3dc951`.

**Is `hu` derived? Yes, from quotient data.** `hom_period_comparison` takes the identity (15.1) as its hypothesis `hu`. `hom_smoothed_identity` proves a statement of exactly this form, for every bump of the family, every continuous φ, every real ψ ∈ C_c and every center t. No unfolding identity is a hypothesis, and no summability or integrability is used. The structure `SmoothingFamily` carries condition (1) of Proposition 4.3 as a field, which asserts summability and integrability for φ = 1 and ψ ≥ 0; the proof does not use that field. The hypotheses do contain the disintegration (13.5) of Haar measure on each orbit.

**This is a reduction.** The quotient data are not constructed for the groups of the manuscript. Propositions 13.1 and 15.1 are not proved unconditionally.

## The claim

For a bump ϱ put Ψ_ϱ(g) = Σ_{γ ∈ G(F)} ϱ(γg) (TeX 1684–1686). In the proof of Proposition 15.1 (TeX 4606–4634), with I_z(g) = H(z·g)⁻¹ φ(z·g) ψ(λ_z(g) − t), the smoothed sum is first the sum over U(F)/G(F) of the left sides of (13.8), and then by (13.4)

S_{t,ϱ} = Σ_z τ(G_z) ∫_{Ω_z} ∫ φ(y) ψ((u(y), a) − t) 𝒫_z(Ψ_ϱ; y, a) da dν(y).

## The proof

1. **Cosets** (`homCosetEquiv`). For each rational point x choose z and γ_x with x = z·γ_x. The pairs (z, γ) correspond to the pairs (x, δ) with δ ∈ G_z(F), by γ = δγ_x. This is the decomposition in the proof of (13.8), for all orbits at once.
2. **Invariance** (`hom_local_invariant`). I_z(δg) = I_z(g) for δ ∈ G_z(F). It follows from the compatibility of heights, since z·δ = z.
3. **Unfolding** (`hom_unfold_lintegral`, `hom_unfold_complex`). With dom z a fundamental domain for G_z(F), the integral over G(𝔸) for the point x is the sum over δ of integrals over dom z. Summing over x gives Σ_z ∫_{dom z} I_z Ψ_ϱ dg. The first theorem is the identity for values in [0, ∞] and needs no convergence. It supplies the absolute convergence for the second.
4. **One orbit** (`hom_unfold_orbit`). `hom_apply_integral` is Proposition 13.1. Here the density and the mass are treated, as described below.
5. **The majorant** (`hom_window_majorant`, `hom_bump_majorant`). For fixed t and k in the support of ϱ, only a finite set s of rational points contributes, by Lemma 4.1 and the finite height windows. On s the summands are at most a constant C. So Σ_x ∫ |summand| ≤ #s · C · mass. This justifies each interchange.

**Jacobian and mass.** The field `haar` says that on dom z, in the coordinates g = h̄ d(ℓ) σ_z(y),

dg = exp(κ(λ_z(g))) · τ(G_z) · dν(y) dℓ dh̄, with dh̄ of mass one on [G_z]¹.

The summand carries exp(−κ(λ_z(g))). `hom_density_shift`, used inside `hom_apply_integral`, cancels the two exponentials before the substitution a = a_z(σ_z(y)) − ℓ. That substitution preserves da. The factor τ(G_z) remains exactly once, outside the integral, because the period is taken with the normalized measure.

## Main statements

| Declaration | Statement |
|---|---|
| `HomRationalOrbits` | U(F) as the union of the orbits z·G(F), with stabilizers G_z(F) |
| `HomHeightMatch` | 𝐡_k(z·γ) = λ_z(γk) and z·γ·k = z·(γk), where λ_z(g) = (u(z·g), a_z(g)) |
| `HomUnfoldingData` | For each z: measurable sections of the orbit map and of Log_z, a fundamental domain for G_z(F), and (13.5) on it |
| `homPeriodize` | Ψ_ϱ as a function on G(F)\G(𝔸). It satisfies the hypothesis `hΨ` by definition |
| `hom_unfold_complex` | The unfolding, the integrability on each domain, and the absolute convergence over the orbits |
| `hom_unfold_orbit` | Proposition 13.1 for I_z on one orbit |
| `hom_bump_majorant` | The majorant |
| `hom_smoothed_unfolding` | **(15.1)** and absolute convergence of its right side, given a finite total absolute integral `hfin` |
| `hom_smoothed_identity` | **The hypothesis `hu`**, with `hfin` proved from the majorant |
| `hom_unfolded_comparison` | (4.7) in case (H) from `hom_period_comparison`, with `hu` replaced by the quotient data |
| `hom_model_unfolding` | The identity in a model, with every hypothesis discharged |

The conclusion of `hom_smoothed_identity` is

```lean
∀ μ ∈ F.bumps, ∀ (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ), Continuous φ → Continuous g →
  HasCompactSupport g → ∀ t, ∫ k, transportedSum κ F.h F.orbit φ g t k ∂μ =
    homPeriodSum H τ act (D.period (Ψ μ)) φ g t
```

which is `hu` with P μ = `D.period (Ψ μ)`, the period (13.3) of `HomPeriodModel`. The group K of the smoothing family is G(𝔸) itself.

## Hypotheses of `hom_smoothed_identity`

| Hypothesis | Meaning | Status |
|---|---|---|
| `H : AdelicData` | Coordinates, ν, da, and (3.1), which is used only to make ν σ-finite. Its volume limit, Brauer data and index are not used | open, `adelic-data` |
| `F : SmoothingFamily`, `hh` | Heights with the metric ratios of Lemma 4.1, finite height windows, probability bumps. The field for condition (1), with its summability and integrability, is not used | open, `family` |
| `D : HomPeriodModel` | [G_z]¹ with its normalized measure and measurable section, the fibers and the shift (13.2) | open, `hom-period-model` |
| `h : HomRationalOrbits`, `Countable Γ` | Elementary for the action of G(F) on U(F). To be instantiated | open |
| `M : HomHeightMatch` | (13.1) and λ_z(γk) = 𝐡_k(z·γ), from the product formula (TeX 3925–3945) | open |
| `U : HomUnfoldingData` | Sections, fundamental domain, and **(13.5)**. This is the substantial premise: right Haar measure, the horizontal determinant, the convergence factors and the product formula | open, `hom-right-haar-data` |
| `hact`, `hchr`, `hΩ` | Measurable orbit maps, character coordinates and orbits | open |
| `dg.IsMulLeftInvariant`, `hτ : 0 < τ z` | G(𝔸) is unimodular; the Tamagawa numbers are positive | open |
| `hρ` | Each bump is ϱ dg with ϱ continuous, nonnegative, of compact support | as in the manuscript; to be supplied with the family |
| `hΨ` | Ψ_μ(p(g)) = Σ ϱ_μ(γg). The definition of Ψ_ϱ | holds for `homPeriodize` |

`HomUnfoldingData` mentions no test, no bump, no sum over orbits and no integral of a function.

## The model

`hom_model_unfolding` takes G = ℝ³ with coordinates (y, a, v), G(F) = ℤ × 0 × ℤ and rational points ℤ. The stabilizer is the plane of (a, v), the character coordinate is a, and G_z(F) = 0 × 0 × ℤ is infinite. The kernel quotient is the circle ℝ/ℤ, so the period is an integral over 0 < v ≤ 1. The mass is 2, the anticanonical exponent is κ = y, and ν = exp(−y)/2 dy. The identity holds for all continuous φ, all real ψ ∈ C_c and all continuous compactly supported ϱ ≥ 0. It shows that `HomRationalOrbits`, `HomHeightMatch`, `HomUnfoldingData` and `hfin` can hold together with an infinite stabilizer, a nontrivial density and a mass different from one.

The model has a single orbit and a commutative group, so it does not test the order of the factors in `haar`. Its exponent κ = y is a boundary coordinate, so it does not test an exponent that depends on the character coordinate. No joint instance of all hypotheses of `hom_smoothed_identity` is given. It is an instance of `hom_smoothed_unfolding`, not of `hom_smoothed_identity`: its heights have no finite windows, since y is unbounded below on ℤ, so it has no `CountingData` with κ(h) = log H. There `hfin` is proved from the compact supports.

## Limits

1. φ and ψ are fixed and ψ is real. Complex ψ follows by the splitting in [the earlier report](ClaudeHomComparisonComplexHeight.md).
2. No limit in t is taken, and no bound uniform in t is claimed. The majorant depends on t.
3. In `hom_unfolded_comparison` the mean one of the bump, and the measurability and the bound of its periods, are still hypotheses. They are not derived from the quotient data here.
4. Several rational orbits may have the same adelic orbit. Nothing here assumes that the Ω_z are disjoint.
5. The number-field inputs are open: sections over the restricted product, (13.5), the mass formula, Lemma 13.3 and Theorem 14.4.

## Proposed integration (not made)

Import line for `Manin.lean`. The module needs `Manin.HomPeriodComplex`, `Manin.HomApply` and `Manin.BumpFamily`, and none of the complex height modules.

```lean
import Manin.HomSmoothedUnfolding
```

Register rows (id, kind, status, source, lean, requires, description; tab separated). The first three are open data.

```
hom-rational-orbits	data	open	§13	Manin.HomRationalOrbits	-	Instantiate the rational orbits and their stabilizers
hom-height-match	data	open	(13.1)	Manin.HomHeightMatch	geometry	Heights of rational points as transported orbit coordinates
hom-unfolding-data	data	open	(13.5)	Manin.HomUnfoldingData	hom-right-haar-data,hom-period-model	Sections, fundamental domains and right Haar disintegration for each orbit
hom-su-invariant	lemma	checked	(13.8)	Manin.hom_local_invariant	hom-rational-orbits	The unfolded test is invariant under the rational stabilizer
hom-su-lintegral	lemma	checked	(13.8)	Manin.hom_unfold_lintegral	hom-su-invariant	Unfold over all orbits for nonnegative functions
hom-su-complex	lemma	checked	(13.8)	Manin.hom_unfold_complex	hom-su-lintegral,hom-su-periodize	Unfold over all orbits for absolutely integrable functions
hom-su-periodize	lemma	checked	§4 p.28	Manin.hom_periodize_measurable	-	The periodized bump is measurable
hom-su-orbit	reduction	checked	Proposition 13.1	Manin.hom_unfold_orbit	hom-apply-integral,hom-model-period,hom-unfolding-data,hom-period-model	Cancel the density and keep one stabilizer mass on each orbit
hom-su-window	lemma	checked	§4 p.28	Manin.hom_window_majorant	-	Majorant from a finite window and a compactly carried measure
hom-su-majorant	lemma	checked	§4 p.28	Manin.hom_bump_majorant	hom-su-window,transport-window,transport-cont	Absolute integrability of the transported sum over a bump
hom-su-sigma	lemma	checked	(3.1)	Manin.hom_volume_sigmaFinite	-	The box bound makes the orbit measure sigma-finite
hom-su-identity	reduction	checked	(15.1)	Manin.hom_smoothed_unfolding	hom-su-complex,hom-su-orbit,hom-height-match	Unfolded identity from a finite total absolute integral
hom-su-hu	reduction	checked	(15.1)	Manin.hom_smoothed_identity	hom-su-identity,hom-su-majorant,hom-su-sigma,family,adelic-data	The unfolding hypothesis of the period comparison for every bump
hom-su-compare	reduction	checked	(4.7)	Manin.hom_unfolded_comparison	hom-su-hu,hom-period-compare,hom-period-inputs,hom-bump-mean,hom-brauer-data,hom-brauer-orbits,hom-index-one,volume-ramified,h-period-equi	Conditional comparison in case H without the unfolded identity as hypothesis
hom-su-model	lemma	checked	(15.1)	Manin.hom_model_unfolding	hom-su-identity,hom-su-window,hom-su-periodize,hom-model-period	The identity in a model with infinite rational stabilizer
```

The other theorems of the file are auxiliary. `hom-unfold-application` can then be replaced by the three data rows and the instantiation of measurability, unimodularity and the bump densities. It stays `open`.

## Checks

Base: `eae6cb8` on `manin/2612-37749-claude-hom-formalize`, Lean 4.19.0. From `manin/`, with `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 Manin/HomSmoothedUnfolding.lean
```

Exit code 0, no warnings. The same check on a copy followed by `#print axioms` for all 52 named declarations also gave exit code 0. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

`lake build`, `check.py` and `Audit.lean` were **not** run, since the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the proofs and was asked to write down the expected statements from the manuscript before reading the Lean file. The same lead session directed both.

**Lean file: pass with notes.** No mathematical error, circularity or inconsistency was found. The reviewer checked on paper that `haar` has the right order of factors and the right sign when the stabilizer is not unimodular, with the SL₂ example of §13. In Lean the reviewer repeated the check and the axiom report, applied the model theorem to concrete functions, and confirmed from the proof term that condition (1) of the smoothing family is not used. The notes concerned a sentence on that condition in a docstring and here, the scope of the model, and missing dependencies in three register rows. They were applied.

Not reviewed: the proofs in the imported files, and the existence of the sections, the fundamental domains and (13.5) for the groups of the manuscript. TeX lines were compared with a local copy of the source, not with the published PDF.
