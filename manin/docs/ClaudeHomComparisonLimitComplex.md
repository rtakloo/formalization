# The limit (4.5) for a complex height test, and the removal of the bump

Issue: [rtakloo/formalization#28](https://github.com/rtakloo/formalization/issues/28). Lean file: [HomComparisonLimitComplex.lean](../Manin/HomComparisonLimitComplex.lean). It continues [the report on (4.7) for complex ψ](ClaudeHomComparisonComplexHeight.md). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`.

**These are reductions.** The limit (4.5) for complex ψ is proved from `AdelicData`, which contains the bound (3.1) and the untwisted limit of Proposition 3.1 for real boundary tests. The translated limit (4.1) needs further open inputs, listed below. Neither Proposition 15.1 nor (4.1) is proved unconditionally.

## The claim

The manuscript takes φ ∈ C(X(𝔸)) and ψ ∈ C_c with complex values (TeX 401–409). The mean (4.4) is

S_t^ad(φ, ψ) = (β/i_U) ∫ φ(y) ψ_D(u(y) − t_D) dν(y), with ψ_D(w) = ∫ ψ(w, a) da,

the outer integral being over the points of U(𝔸) orthogonal to Br(X) (TeX 1706–1715). Equation (4.5) says that, as the boundary coordinates t_j tend to infinity (TeX 1729–1740),

S_t^ad(φ, ψ) → β ∫ φ dω_H ∫ ψ dt,

where φ is integrated over the same Brauer set and dt is the lattice measure, written dw in the manuscript. The proof of Proposition 4.3 combines (4.5) with (4.7) and lets the bump shrink, which gives (4.1) for smooth metrics (TeX 1807–1817). The previous files had (4.5) for real ψ only.

## The class of tests and the target

`ComplexHeightTest ψ` says that ψ : V → ℂ is continuous with compact support. No smoothness, positivity or product form is asked. The real and imaginary parts are real tests of the kind used in `MeanLimit`, and every such real test is a complex one.

`complexMeanTarget D dt φ ψ` is β · ∫ φ dω · ∫ ψ dt. The last factor is the complex Bochner integral with respect to dt. It is linear in ψ, without conjugation and without an additional constant. The index i_U does not occur in the target: it is in the mean (4.4) and cancels by dt = i_U⁻¹ dt_D da, with dt_D the coordinate measure on the boundary.

## What is proved

| Declaration | Statement |
|---|---|
| `complex_height_test_re`, `complex_height_test_im`, `complex_height_test_ofReal` | Real and imaginary parts are real tests; real tests are complex tests |
| `complex_target_ofReal`, `complex_target_split` | The target for real ψ is the one in `MeanLimit`; for complex ψ it is the combination of those for Re ψ and Im ψ |
| `ComplexMeanLimit` | (4.5) for all continuous φ and all complex height tests, along a filter of translates |
| `meanLimit_of_complex` | The complex limit contains the real one |
| `complexMeanLimit_of_real` | The real limit gives the complex one, for a mean that splits |
| `finite_compacts_of_adelicData` | dt is finite on compact sets, by the lattice normalization. It is not a new hypothesis |
| `hom_height_mean_limit` | **(4.5) for complex ψ**, as ⟨L, t⟩ → ∞ for every nonzero L in C |
| `hom_height_mean_boundary` | (4.5) for complex ψ in the range of the manuscript: only the boundary coordinates tend to infinity |
| `hom_height_mean_brauer` | The first form with the adelic integral written over the Brauer set |
| `complex_smoothed_limit` | (4.5) and (4.7) for complex ψ give S_{t,ϱ} → target for each bump of the family |
| `complex_transported_one` | S_t(1) is the sum of φ(x) ψ(h(x) − t) / H(x) |
| `complex_translated_limit` | Removal of the bump for complex ψ, from the real (4.5) and the real (4.7) |
| `hom_height_translated_limit` | (4.1) for complex ψ from the real (4.7) for the comparison mean |
| `hom_height_translated` | **(4.1) for complex ψ in case (H)**, from the inputs of `hom_period_comparison`. Neither (4.5) nor (4.7) is a hypothesis |

The exact type of the main result, with the section variables:

```lean
theorem hom_height_mean_limit [Fintype BX] [AddCommGroup BX]
    [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A] [OpensMeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    [MeasurableSpace Y] [MeasurableSpace Z] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [BorelSpace Z] {r : ℕ} {D : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E}
    {dt : Measure (E →L[ℝ] ℝ)} {ω : Measure A} {evX : BX → A → ℂ}
    (H : AdelicData D C dt ω evX Y Z r) [FiniteDimensional ℝ Z] :
    ComplexMeanLimit D dt (deepFilter C) id (homHeightMean H)
```

Unfolded: for all continuous φ : A → ℂ and all ψ : (E →L[ℝ] ℝ) → ℂ with `ComplexHeightTest ψ`, `homHeightMean H φ ψ t` tends to `D.beta * (∫ a, φ a ∂D.omega) * ∫ w, ψ w ∂dt` along `deepFilter C`.

`hom_height_mean_boundary` has the same data and, for `l : Filter ι` and `t : ι → (E →L[ℝ] ℝ)`, the hypothesis `∀ i, Tendsto (fun n => t n (H.boundary i)) l atTop`. Its conclusion is `ComplexMeanLimit D dt l t (homHeightMean H)`.

`hom_height_translated` has the hypotheses of `hom_period_comparison`, and in addition `hh`, `BorelSpace (E →L[ℝ] ℝ)`, `FiniteDimensional ℝ E`, `LocallyCompactSpace K` and `OpensMeasurableSpace K`. The range of Proposition 15.1 is the case C = Eff(X). Its conclusion is, for continuous φ and `ComplexHeightTest ψ`,

```lean
Tendsto (fun t => ∑' x, complexWeight D φ ψ t x) (deepFilter C)
  (𝓝 (complexMeanTarget D dt φ ψ))
```

where `complexWeight D φ ψ t x = φ (D.adelic x) * ψ (D.multiheight x - t) * (D.height x)⁻¹`.

## Why the removal of the bump is included

It adds no application premise. The real theorem `translatedAlong_of_family` removes the bump for Re ψ and Im ψ separately, and `tendsto_complexWeight` recombines the limits. In case (H) the real estimate (4.7) is supplied by `hom_period_comparison`, so the conclusion rests on the inputs already listed in the earlier reports.

One of them deserves attention. `SmoothingFamily` contains condition (1) of Proposition 4.3, the uniform bound of the smoothed sums with φ = 1 and ψ ≥ 0. The removal uses it, through the box bound (4.6). In the previous file this field was not used. In case (H) the bound is the first assertion of Proposition 15.1. `hom_height_smoothed_bounded` proves it from the other inputs for one bump, but the construction of the family with this field is still open.

## Hypotheses

| Hypothesis | Use | Status |
|---|---|---|
| φ continuous, `ComplexHeightTest ψ` | The tests | as in the manuscript |
| `H : AdelicData` | Chart, measures, (3.1), **the untwisted limit of Proposition 3.1 for real boundary tests**, continuity of the Brauer evaluations, β = #Br_X, ω_H restricted to the Brauer set, lattice normalization | open, `adelic-data` |
| `ht` in `hom_height_mean_boundary` | The range of t | part of the statement |
| `hs` in `complexMeanLimit_of_real` | The complex mean splits. Proved for the comparison mean, as `hom_height_mean_split` | supplied |
| `hm`, `he` in `complex_smoothed_limit`, `complex_translated_limit` | (4.5) and (4.7). General lemmas only | supplied or open at the application |
| `he` in `hom_height_translated_limit` | (4.7) for real ψ. In `hom_height_translated` it is supplied by `hom_period_comparison` | open, `error` |
| `F : SmoothingFamily` | Transported heights with the metric ratios of Lemma 4.1, small bumps, and the bound of condition (1), which is used here | open, `family` |
| `hh` | κ(h(x)) = log H(x) | open, part of the geometric data |
| `hi`, `hL`, `hb`, `hx`, `hr`, `hτ`, `horb`, `hl`, `hm`, `hP`, `hM`, `hu` in `hom_height_translated` | As in `hom_height_comparison`; see [the previous report](ClaudeHomComparisonComplexHeight.md#hypotheses). `hu` and `hr` concern real tests only | open |

No hypothesis of `hom_height_mean_limit`, `hom_height_mean_boundary` or `hom_height_translated` mentions a complex height test.

## Limits

1. The volume limit inside `AdelicData` is the analytic content of (4.5). It is assumed, for real boundary tests.
2. φ and ψ are fixed. No rate and no uniformity in them is claimed.
3. (4.1) is obtained for the metric of the smoothing family. The passage to other continuous metrics (TeX 1819–1832) is not stated for complex ψ here. For real ψ it is `translatedAlong_of_metricShift`.
4. If C contains L and −L with L ≠ 0, then `deepFilter C` is trivial and the limits along it say nothing. `hom_height_mean_boundary` does not depend on that filter.
5. No example is given for which all hypotheses of `hom_height_translated` are proved.
6. Case (G) uses compact sets of directions. `hom_height_mean_boundary` covers that range for the mean, but (4.1) in case (G) is not treated.

## Proposed integration (not made)

Import line for `Manin.lean`, after `Manin.HomComparisonComplexHeight`. At `8247eca` the bootstrap branch has `Manin.HomPeriodComplexHeight` but not `Manin.HomComparisonComplexHeight`, which must be integrated first with its [register rows](ClaudeHomComparisonComplexHeight.md).

```lean
import Manin.HomComparisonLimitComplex
```

Register rows (id, kind, status, source, lean, requires, description; tab separated), one for each of the 16 theorems:

```
hom-climit-re	lemma	checked	§1	Manin.complex_height_test_re	-	The real part of a complex height test
hom-climit-im	lemma	checked	§1	Manin.complex_height_test_im	-	The imaginary part of a complex height test
hom-climit-test-real	lemma	checked	§1	Manin.complex_height_test_ofReal	-	Real height tests are complex height tests
hom-climit-target-real	lemma	checked	(4.5)	Manin.complex_target_ofReal	-	The target for a real height test
hom-climit-target	lemma	checked	(4.5)	Manin.complex_target_split	integral-parts	Split the target for a complex height test
hom-climit-contains	lemma	checked	(4.5)	Manin.meanLimit_of_complex	hom-climit-test-real,hom-climit-target-real	The complex mean limit contains the real one
hom-climit-real	reduction	checked	(4.5)	Manin.complexMeanLimit_of_real	hom-climit-re,hom-climit-im,hom-climit-target	The real mean limit gives the complex one for a mean that splits
hom-climit-compact	lemma	checked	§1, eqn:lattice	Manin.finite_compacts_of_adelicData	adelic-data	The lattice measure is finite on compact sets
hom-climit-mean	reduction	checked	(4.5)	Manin.hom_height_mean_limit	hom-climit-real,hom-climit-compact,hom-cheight-mean,mean,adelic-data	Complex height-test mean limit on the deep filter
hom-climit-boundary	reduction	checked	(4.5)	Manin.hom_height_mean_boundary	hom-climit-real,hom-climit-compact,hom-cheight-mean,mean-boundary,adelic-clopen,adelic-data	Complex height-test mean limit when only the boundary coordinates escape
hom-climit-brauer	reduction	checked	(4.5)	Manin.hom_height_mean_brauer	hom-climit-mean,adelic-data	Complex mean limit with the integral over the Brauer set
hom-climit-smoothed	lemma	checked	Proposition 4.3	Manin.complex_smoothed_limit	family	Limit of the smoothed sums for each bump from the complex estimates
hom-climit-one	lemma	checked	(4.1)	Manin.complex_transported_one	-	The transported sum at the identity
hom-climit-remove	reduction	checked	(4.1)	Manin.complex_translated_limit	complex-translate,family-limit,family	Remove the bump for a complex height test
hom-climit-translated	reduction	checked	(4.1)	Manin.hom_height_translated_limit	hom-climit-remove,hom-climit-compact,mean,error,family,adelic-data	Complex translated limit from the real comparison estimate
hom-climit-h	reduction	checked	(4.1)	Manin.hom_height_translated	hom-climit-translated,hom-period-compare,hom-period-inputs,hom-period-model,hom-bump-mean,hom-unfold-application,hom-brauer-data,hom-brauer-orbits,hom-index-one,volume-ramified,h-period-equi,family,adelic-data	Conditional translated limit in case H for complex height tests
```

`translated`, `error`, `family`, `adelic-data` and `hom-unfold-application` stay `open`.

## Checks

Base: `88c013d` on `manin/2612-37749-claude-hom-formalize`, Lean 4.19.0. From `manin/`, with `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 -o .lake/build/lib/lean/Manin/HomComparisonComplexHeight.olean -i .lake/build/lib/lean/Manin/HomComparisonComplexHeight.ilean Manin/HomComparisonComplexHeight.lean
lean -j1 Manin/HomComparisonLimitComplex.lean
```

Both gave exit code 0, the second without warnings. The first command compiles the previous module, which the new one imports. The same check on a copy of the new file followed by `#print axioms` for all 19 declarations also gave exit code 0. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

`lake build`, `check.py` and `Audit.lean` were **not** run: another Lean build was using the shared machine, and the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the proofs and was asked to fix the expected statements from the manuscript before reading the Lean file. The same lead session directed both.

**Lean file: pass.** No mathematical or Lean error and no undisclosed premise was found. The reviewer repeated the Lean check and the axiom report. As tests, the reviewer recovered the real limit from the complex one, the limit on `deepFilter C` from the one in the boundary range, and the fully unfolded form of (4.5). In this document the reviewer pointed out errors in two TeX references, the list of additional hypotheses of `hom_height_translated`, and the notation for the lattice measure.

After these were corrected, the reviewer confirmed the final Lean file (shasum `2d18e2b90f02e2bdaef20ea5f567dd50f3ff5ad3`) and this document.

Not reviewed: the proofs in the imported files, whether the data structures exist for an actual G and H or are jointly satisfiable, and the truth of the manuscript inputs. TeX lines were compared with a local copy of the source, not with the published PDF.
