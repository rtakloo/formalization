# Corollary 14.6 for complex test functions

Issue: [rtakloo/formalization#12](https://github.com/rtakloo/formalization/issues/12). Lean file: [HomPeriodComplex.lean](../Manin/HomPeriodComplex.lean). It continues [the real-valued report](ClaudeHomPeriodApplication.md). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`.

**This is a reduction. Corollary 14.6 and Proposition 15.1 are not proved unconditionally.** Theorem 14.4 for real test functions, the geometric and volume inputs, and the data of the quotient periods are hypotheses.

## The claim

Corollary 14.6 (`coro:mean`, TeX 4553–4595) is stated for Ψ ∈ C_c([G]), which may be complex. `HomPeriodApplication.lean` treats real periods P : O → Y → Z → ℝ with a real mean. Here the periods and the mean are complex, with the same weights τ(G_z), the same box B and the same test functions φ and ψ.

## What is proved from what

**The main statements**

1. `hom_model_mean`: for every continuous, compactly supported Ψ : [G] → ℂ, the sum in Corollary 14.6 tends to zero. 𝒫_z(Ψ; y, a) is the quotient integral of Ψ, and the mean is ∫Ψ over [G]. The only input about limits of periods is `HomRealEquidistribution`: Theorem 14.4 for every **real** test function in C_c([G]). The volume bound (3.1), Lemma 14.2 and Corollary 3.4 also remain analytic inputs.
2. `hom_model_sum_replace`: the use in (15.1). For such Ψ, continuous complex φ and continuous compactly supported **real-valued** ψ, the sum with the periods minus ∫Ψ times the orbit sum without them tends to zero along `deepFilter C`.

**The three levels of the decomposition**

| Level | Theorem | Statement |
|---|---|---|
| Period | `hom_model_parts` | Re 𝒫_z(Ψ) = 𝒫_z(Re Ψ), and the same for Im, for bounded measurable Ψ |
| Mean | `hom_model_limits` | Re ∫Ψ = ∫Re Ψ, and the same for Im. With the first line this gives Theorem 14.4 for both parts of Ψ |
| Deviation | `hom_complex_deviation_ge`, `hom_complex_deviation_le`, `hom_complex_deviation_iff` | Each real deviation is at most the complex one. For measurable P, u and B, second countable W and Z and s-finite `da`, the complex one is at most their sum, so the complex limit holds exactly when both real limits hold |

**For any function P with given bounds**

| Theorem | Statement |
|---|---|
| `hom_complex_limit` | Separate sequential limits of Re P and Im P give the sequential limit 0 of ‖P − m‖ |
| `hom_complex_mean` | The corollary for P. It applies `hom_period_mean` to the real function ‖P − m‖, whose deviation from zero is the complex deviation (`hom_complex_deviation_norm`). This needs no measurability of P or B |
| `hom_complex_mean_parts` | The same conclusion from **two** applications of `hom_period_mean`, to Re P and Im P, through `hom_complex_deviation_iff`. It needs measurable P and B, and second countable W |
| `hom_complex_split` | A tested orbit sum is the sum for Re P plus i times the sum for Im P. Both of these sums converge absolutely. For the tests of (15.1) and the full period, integrability is stated in `hom_complex_sum_bounded` |
| `hom_complex_replace` | The exchange with the tests, by two applications of `hom_period_replace` |
| `hom_complex_sum_bounded` | Absolute convergence of (15.1) for bounded measurable complex periods, with a bound independent of t |
| `hom_complex_sum_replace` | (15.1) with complex P |
| `hom_complex_deviation_ofReal`, `hom_complex_sum_ofReal` | For real P and m these are the definitions of the real theory |

**The quotient periods**

`HomPeriodModel` contains the data of (13.3) for all rational orbits at once: G_z(𝔸) → G(𝔸), Log_z, the quotient [G_z]¹ with a section and its normalized invariant measure, and the map G(𝔸) → [G]. It contains no test function, limit or mean.

| Theorem | Statement |
|---|---|
| `hom_model_period` | The period is the integral at **every** lift g of (y, a). Values in a real Banach space are allowed |
| `hom_model_period_real` | For real Ψ it is `homPeriod` |
| `hom_model_bound`, `hom_model_integrable` | A bound for Ψ bounds the periods at every (y, a) with a lift; bounded measurable tests are integrable on each coset |
| `hom_model_measurable` | With measurable lifts, (y, a) ↦ 𝒫_z(Ψ; y, a) is measurable. In the real report this was the open hypothesis `hP` |

`hom_model_bound` and `hom_model_measurable` also hold for real Ψ. So they can supply `hM` and `hP` in `hom_period_bumpError` for the bumps Ψ_μ. That application is not made here.

**Example.** `hom_model_example_*`: one orbit on ℝ × ℝ, with [G] replaced by the one-point compactification of ℝ and the unit mass at infinity. Theorem 14.4 for all real tests is then continuity at infinity. Every hypothesis of `hom_model_mean` is proved, for every continuous complex Ψ. The period is Ψ(y). The example is not arithmetic: c = 0 and the place condition is trivial. It tests that the hypotheses of `hom_model_mean` are consistent, with periods that are not constant. It is a weak test of `HomPeriodModel`: the kernel quotient is a point, so averaging and the sides of the translations are not tested. The map G → [G] is not onto and the unit mass lies outside its image, which cannot happen for the actual [G]. There is no example for `hom_model_sum_replace`, `HomMeasurableLift` or `AdelicData`.

## Remaining inputs

| Hypothesis | Manuscript | Status |
|---|---|---|
| `hl : HomRealEquidistribution` | Theorem 14.4 for real Ψ ∈ C_c([G]). The place is fixed before the sequence | open, `h-period-equi` |
| `HomPeriodModel` | The actual G_z(𝔸), Log_z, [G_z]¹ and [G]: the fibers of g ↦ z·g, (13.2) for the shift, a Borel section of G_z(𝔸)¹ → [G_z]¹, and the invariant measure of mass one | open, `hom-period-model` |
| `HomMeasurableLift` | A measurable choice of g with z·g = y and a_z(g) = a. The proof of Proposition 13.1 takes local sections (TeX 3997–4001). Used only in `hom_model_sum_replace` | open, row proposed below; part of `hom-period-model` |
| `HomPeriodInputs`, `hL` | Lemmas 14.1 and 14.2, Lang's theorem, Chebotarev with Corollary 3.4 | open, `hom-period-inputs` |
| `hb` in `hom_model_mean` | (3.1). In the adelic theorem it is a field of `AdelicData` | open, `volume-bound` |
| `hN`, or `horb` and `hτ` | The multiplicity bound, from (13.6) | open, `hom-brauer-orbits` |
| `hp`, `dx` | G(𝔸) → [G] is Borel, and compact sets of [G] have finite measure. Tamagawa measure on [G] has both properties | not instantiated |
| `HomBrauerBridge`, `AdelicData` | see the earlier reports | open |
| (15.1) itself | That the smoothed sum equals the sum with periods. It is **not** used here: both sides of `hom_model_sum_replace` are on the unfolded side | open, `hom-unfold-application` |

`hl` is not the conclusion in another form. It concerns real tests and sequences of points at one place, and contains no sum over orbits, integral over Ω_z or uniformity. The conclusion is for complex tests and is integrated over all orbits.

## Limits

1. `dx` is any measure finite on compact sets. That it is Tamagawa measure of mass one enters only through `hl`.
2. The theorems fix Ψ and the box. No uniformity in Ψ is claimed.
3. The bump of §4 is real and nonnegative, so Proposition 15.1 itself needs only the real theory. The complex form is needed for the corollary as stated.
4. φ is complex, but the height test ψ is real-valued, as in `homOrbitSum` and `BumpError`. In the manuscript both are complex (TeX 401–408). Complex ψ follows by linearity; this is not formalized for (15.1). `hom_complex_replace` allows complex tests.
5. The weights are meant to be nonnegative. `hom_complex_mean` and `hom_model_mean` do not assume it, and `ENNReal.ofReal` replaces a negative weight by zero.
6. `hom_complex_sum_bounded` takes all of `HomPeriodInputs`, as the real theorem does, but uses only `orbit` and `lift`.
7. Without measurable periods and a measurable box, `∫⁻` in `homComplexDeviation` is a lower integral. `hom_model_measurable` gives measurable periods when the lifts are measurable.

## Proposed integration (not made)

Import line for `Manin.lean`, after `Manin.HomPeriodApplication`:

```lean
import Manin.HomPeriodComplex
```

Register rows (id, kind, status, source, lean, requires, description; tab separated), with the ids now in the bootstrap register:

```
hom-real-equidistribution	paper	open	Theorem 14.4	Manin.HomRealEquidistribution	h-period-equi,hom-period-model	Theorem 14.4 for every real compactly supported test function
hom-measurable-lift	data	open	Proposition 13.1	Manin.HomMeasurableLift	hom-period-model	Measurable lifts of the orbit and character coordinates
hom-complex-limit	lemma	checked	Corollary 14.6	Manin.hom_complex_limit	-	Limit of the absolute deviation from the limits of both parts
hom-complex-deviation-norm	lemma	checked	Corollary 14.6	Manin.hom_complex_deviation_norm	-	The complex deviation as a real deviation from zero
hom-complex-deviation-real	lemma	checked	Corollary 14.6	Manin.hom_complex_deviation_ofReal	-	The complex deviation of real periods
hom-complex-deviation-ge	lemma	checked	Corollary 14.6	Manin.hom_complex_deviation_ge	-	Bound the deviations of both parts by the complex deviation
hom-complex-deviation-le	lemma	checked	Corollary 14.6	Manin.hom_complex_deviation_le	-	Bound the complex deviation by the sum of both parts
hom-complex-deviation-iff	lemma	checked	Corollary 14.6	Manin.hom_complex_deviation_iff	hom-complex-deviation-ge,hom-complex-deviation-le	The complex limit is equivalent to both real limits
hom-complex-mean	reduction	checked	Corollary 14.6	Manin.hom_complex_mean	hom-complex-limit,hom-complex-deviation-norm,hom-period-mean,hom-period-inputs,volume-bound,hom-period-multiplicity	Integrated deviation of complex periods tends to zero
hom-complex-mean-parts	reduction	checked	Corollary 14.6	Manin.hom_complex_mean_parts	hom-complex-deviation-iff,hom-period-mean,hom-period-inputs,volume-bound,hom-period-multiplicity	The complex deviation limit from two real applications
hom-complex-split	lemma	checked	(15.1)	Manin.hom_complex_split	hom-orbit-box-bound,hom-box-integrable,volume-bound,hom-period-multiplicity	Split a tested orbit sum into real and imaginary periods
hom-complex-replace	reduction	checked	Corollary 14.6	Manin.hom_complex_replace	hom-complex-split,hom-period-replace-box,hom-period-inputs,volume-bound,hom-period-multiplicity	Exchange the complex period limit with the orbit sum and both integrals
hom-complex-sum-real	lemma	checked	(15.1)	Manin.hom_complex_sum_ofReal	adelic-data	The unfolded sum for real periods
hom-complex-sum-bounded	reduction	checked	(15.1)	Manin.hom_complex_sum_bounded	hom-period-inputs,hom-period-multiplicity,hom-orbit-box-bound,hom-box-integrable,hom-test-box,hom-test-measurable,hom-brauer-data,hom-brauer-orbits,adelic-data	Absolute convergence and uniform bound for complex periods
hom-complex-sum-replace	reduction	checked	Proposition 15.1	Manin.hom_complex_sum_replace	hom-complex-replace,hom-period-inputs,hom-period-multiplicity,hom-class-pairing,hom-test-box,hom-test-measurable,hom-period-one,hom-brauer-data,hom-brauer-orbits,adelic-data,deep	Replace complex periods by their mean in the unfolded sum
hom-model-period	reduction	checked	(13.3)	Manin.hom_model_period	hom-fiber-iff,hom-period-translate,hom-period-model	The quotient period is the integral at every lift
hom-model-period-real	reduction	checked	(13.3)	Manin.hom_model_period_real	hom-model-period,hom-period-model	Agreement with the real period
hom-model-bound	reduction	checked	(13.3)	Manin.hom_model_bound	hom-model-period,hom-period-model	Bound the periods by the test function
hom-model-integrable	reduction	checked	(13.3)	Manin.hom_model_integrable	hom-period-model	Integrability of bounded tests on each coset
hom-model-parts	reduction	checked	(13.3)	Manin.hom_model_parts	hom-model-period,hom-model-integrable,hom-period-model	Real and imaginary parts of the quotient period
hom-model-measurable	reduction	checked	(13.3)	Manin.hom_model_measurable	hom-model-period,hom-measurable-lift,hom-period-model	Joint measurability of the periods from measurable lifts
hom-model-limits	reduction	checked	Theorem 14.4	Manin.hom_model_limits	hom-model-parts,hom-real-equidistribution,hom-period-model	Limits and means of both parts of a complex test function
hom-complex-model-mean	reduction	checked	Corollary 14.6	Manin.hom_model_mean	hom-complex-mean,hom-model-limits,hom-model-bound,hom-real-equidistribution,hom-period-inputs,volume-bound,hom-period-multiplicity,hom-period-model	Corollary 14.6 for complex test functions from Theorem 14.4 for real ones
hom-complex-model-sum	reduction	checked	Proposition 15.1	Manin.hom_model_sum_replace	hom-complex-sum-replace,hom-model-limits,hom-model-bound,hom-model-measurable,hom-measurable-lift,hom-real-equidistribution,hom-period-inputs,hom-brauer-data,hom-brauer-orbits,hom-period-model,adelic-data	Replace the periods of a complex test function by its mean
hom-model-example-period	lemma	checked	Corollary 14.6	Manin.hom_model_example_period	hom-model-period	Period of the one-orbit example
hom-model-example-limit	lemma	checked	Corollary 14.6	Manin.hom_model_example_limit	hom-model-period	Equidistribution at infinity in the example
hom-model-example-mean	lemma	checked	Corollary 14.6	Manin.hom_model_example_mean	hom-complex-model-mean,hom-model-example-period,hom-model-example-limit	Apply the complex corollary to the example
```

These rows cover all 25 theorems of the file. The existing row `hom-period-model` has an empty Lean column; `Manin.HomPeriodModel` is now a Lean form of the quotient part of that data. `hom-period-replace` and `h-openperiod-application` stay `open`. `hom-period-replace` should also require `hom-complex-model-mean` and `hom-complex-model-sum`.

## Checks

Base: `8e830a9` on `manin/2612-37749-claude-hom-formalize`. The bootstrap tip `a4f6d00` has the same `HomPeriodApplication.lean`, and its `HomBrauerBridge.lean` differs only in two instance modifiers. In `manin/`, with Lean 4.19.0 and `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 -o .lake/build/lib/lean/Manin/HomPeriodComplex.olean Manin/HomPeriodComplex.lean
```

Exit code 0, no warnings. `#print axioms` on all 32 named declarations reports only `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`. `lake build Manin.HomPeriodComplex` also succeeded; it rebuilt `HomBrauerBridge`, `HomPeriodApplication` and this module. The full `lake build` was started and then stopped before it finished, because it ran three Lean processes at once on a shared machine; it reported no error up to that point. Its default target does not import this module. `check.py` and `Audit.lean` were **not** run: the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the proofs and read the manuscript statements before the Lean types. The same lead session directed both.

**Verdict: pass.** The first round passed with notes: no mathematical error, six corrections and six optional points. All were acted on. The changes to Lean statements are the new theorem `hom_complex_mean_parts` and the summability now in the conclusion of `hom_complex_split`. The reviewer also built a `HomPeriodModel` in Lean, outside this repository, for an arbitrary finite group G with a subgroup Γ and quotient Γ\G, as a test of the left and right conventions.

The second round passed on the exact Lean file published here (shasum `bc2d2e89dcbd3c872f1467b65c94ac2e60180f93`). It repeated the Lean check, with exit code 0 and no warnings, and the axiom report for all 32 declarations. Two of its three optional wording points were then applied to this document. The third is not applied: the docstring of `hom_complex_deviation_iff` mentions only measurable periods, while the theorem also needs measurable u and B, as stated above.

Not reviewed: the proofs in the imported files, and the truth of Theorem 14.4 and the other manuscript inputs.
