# The comparison mean and (4.7) for a complex height test

Issue: [rtakloo/formalization#23](https://github.com/rtakloo/formalization/issues/23). Lean file: [HomComparisonComplexHeight.lean](../Manin/HomComparisonComplexHeight.lean). It continues [the report on (15.1) for complex ψ](ClaudeHomPeriodComplexHeight.md). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`.

**This is a reduction. Proposition 15.1 is not proved unconditionally.** Lemma 13.3, the ramified half of Proposition 3.1, Theorem 14.4, the geometric inputs of §14, i_U = 1, the adelic data and the unfolded identity (15.1) are hypotheses.

## The claim

The manuscript takes ψ ∈ C_c with complex values (TeX 401–409). In §4 it defines S_t(k), S_{t,ϱ} and the comparison mean (4.4) for such ψ (TeX 1678–1735), and (4.7) is the estimate S_{t,ϱ} = S_t^ad(φ, ψ) + o(1) (TeX 1787–1795). The proof of Proposition 15.1 (TeX 4606–4648) replaces the periods in (15.1) by one, applies (13.6), discards the classes outside Br(X) and obtains the comparison mean. The previous file did the first step for complex ψ. This file does the others, and states (4.7) for complex ψ.

## What is proved

In the table, ψ_D(w) = ∫ ψ(w, a) da.

| Declaration | Statement |
|---|---|
| `complexTransportedSum` | S_t(k) for complex ψ |
| `ComplexBumpError` | (4.7) for complex ψ: for each bump of the family and all continuous φ and ψ ∈ C_c |
| `homHeightTerm` | ∫ φ e ψ_D(u − t_D) dν, the term of a class e in the display after (15.1) |
| `homHeightMean` | (4.4): β(X)/i_U times the integral of φ ψ_D(u − t_D) over the points of U(𝔸) orthogonal to Br(X) |
| `complex_transported_ofReal`, `hom_height_term_ofReal`, `hom_height_mean_ofReal` | For real ψ these are `transportedSum`, `homAdelicTerm` and `comparisonMean` |
| `bumpError_of_complex` | (4.7) for complex ψ contains (4.7) for real ψ |
| `complex_transported_split`, `complex_smoothed_split` | S_t(k) and S_{t,ϱ} are the combinations of those for Re ψ and Im ψ; the integral over the bump converges |
| `hom_height_marginal_split`, `hom_height_real_integrable`, `hom_height_integrable` | ψ_D splits, and φ ψ_D(u − t_D) is integrable on U(𝔸) |
| `hom_height_mean_split`, `hom_height_term_split` | The comparison mean and the term of each class split |
| `hom_height_mean_bounded` | The comparison mean is bounded uniformly in t |
| `hom_height_brauer_split` | For each t, the sum over Br_U is i_U times the comparison mean plus the classes outside Br_X |
| `hom_height_brauer_reduction` | The difference tends to 0. This is `hom_brauer_adelic_reduction` for Re ψ and Im ψ |
| `hom_height_orbit_terms` | With (13.6), the orbit sum converges and is the sum over Br_U |
| `hom_height_orbit_mean` | **Orbit sum − i_U · comparison mean → 0 for complex ψ.** This is the step missing before |
| `hom_height_sum_mean`, `hom_model_height_mean` | (15.1) with complex periods of mean m, or the periods of complex Ψ ∈ C_c([G]), minus m · i_U · comparison mean → 0 |
| `complexBumpError_of_real`, `hom_height_bumpError` | (4.7) for real ψ implies (4.7) for complex ψ |
| `hom_height_comparison` | **(4.7) for complex ψ in case (H)**, from the hypotheses of `hom_period_comparison` together with `hh`, `hs`, and local compactness and Borel measurability of the group K |
| `hom_height_smoothed_bounded` | S_{t,ϱ} is bounded uniformly in t, the first assertion of Proposition 15.1. It does not take a `SmoothingFamily`, because that structure contains such a bound for φ = 1 and ψ ≥ 0 |

The limits are along `deepFilter C`: ⟨L, t⟩ → ∞ for every nonzero L in C. For C = Eff(X) this is the range of Proposition 15.1. If C contains L and −L with L ≠ 0, the filter is trivial and the limits say nothing.

## Why the splittings hold

None of them is a hypothesis.

1. In the character coordinates, a ↦ ψ(w, a) is continuous with compact support.
2. On U(𝔸), the volume bound (3.1) makes each φ e ψ_D(u − t_D) integrable for real ψ. Here |e| = 1 for every class, also those which do not extend to X(𝔸).
3. The sum S_t(k) has finitely many nonzero terms, by the finite height windows.
4. In k, the bump has compact support, so the same finite set of points serves for all k in the support and S_t(k) is integrable.

## Hypotheses

| Hypothesis | Use | Status |
|---|---|---|
| φ continuous, ψ continuous with compact support | The tests | as in the manuscript |
| `AdelicData` | Chart, measures, (3.1), the untwisted case of Proposition 3.1, β = #Br_X, lattice normalization | open, `adelic-data` |
| `hb : HomBrauerBridge` | Br_U and Br_X evaluations | open, `hom-brauer-data` |
| `horb`, `hτ`, `hΩ` | Orbit identity (13.6), nonnegative weights, measurable orbits | open, `hom-brauer-orbits` |
| `hr : HomRamifiedLimit` | Second case of Proposition 3.1, for real tests of the boundary coordinates | open, `volume-ramified` |
| `hx : H.index = 1` | i_U = 1, in `hom_height_comparison` only | open, `hom-index-one` |
| `hi : HomPeriodInputs`, `hL` | Lemmas 14.1 and 14.2, Lang, Chebotarev with Corollary 3.4 | open, `hom-period-inputs` |
| `HomPeriodModel`, `HomMeasurableLift`, `hp` in `hom_model_height_mean` | Quotient [G_z]¹, measurable lifts, projection to [G] | open, `hom-period-model`, `hom-measurable-lift` |
| `hl` | Theorem 14.4, for the real period of each bump, or for real tests on [G] in `hom_model_height_mean` | open, `h-period-equi`, `hom-real-equidistribution` |
| `hm : mean μ = 1`, `hP`, `hM` | Mean, measurability and bound of the period of the bump | open, `hom-bump-mean`, `hom-period-model` |
| `hu` | Unfolded identity (15.1) for the smoothed sums, **for real ψ only** | open, `hom-unfold-application` |
| `SmoothingFamily` in the theorems on (4.7) | Transported heights with the local metric ratios of Lemma 4.1, the bumps, and the bound of condition (1) in Proposition 4.3. That bound is not used in these proofs | open, `family` |
| `ha`, `hq`, `h1`, `ho` in `hom_height_smoothed_bounded` | The same heights and metric ratios, listed one by one without the bound | open, `ratios`, `bump` |
| `he` | (4.7) for real ψ. Hypothesis of `complexBumpError_of_real` and `hom_height_bumpError` only; in `hom_height_comparison` it is supplied by `hom_period_comparison` | open, `error` |
| `hh` | κ(h(x)) = log H(x) | open, part of the geometric data |
| `hs` | Each bump of the family is carried by a compact set. The manuscript takes compactly supported bumps (TeX 1687–1689), but `SmoothingFamily` does not record it | to be supplied with the family, `bump` |

No hypothesis mentions a complex height test. The condition `hm` in the general lemma `complexBumpError_of_real` relates the complex mean to the real one. For the comparison mean it is proved, as `hom_height_mean_split`.

## Limits

1. The identity `hu` is used for real ψ and is not proved. That the smoothed sum is (15.1) is the open row `hom-unfold-application`.
2. φ, ψ and the bump are fixed. No uniformity in them is claimed.
3. The limit (4.5) of the comparison mean and the removal of the bump (Proposition 4.3) are not extended to complex ψ here.
4. No example is given for which all hypotheses of `hom_height_comparison` are proved.

## Proposed integration (not made)

Import lines for `Manin.lean`, after `Manin.HomPeriodComplex`. Neither module is in the bootstrap branch at `18c39a3`. The first must be integrated before the second, with its [register rows](ClaudeHomPeriodComplexHeight.md).

```lean
import Manin.HomPeriodComplexHeight
import Manin.HomComparisonComplexHeight
```

Register rows (id, kind, status, source, lean, requires, description; tab separated), one for each of the 22 theorems:

```
hom-cheight-real	lemma	checked	§4 p.28	Manin.complex_transported_ofReal	-	The transported sum for a real height test
hom-cheight-error-real	lemma	checked	(4.7)	Manin.bumpError_of_complex	family	The complex estimate contains the real one
hom-cheight-transport	lemma	checked	§4 p.28	Manin.complex_transported_split	transport-sum	Split the transported sum for a complex height test
hom-cheight-smoothed	lemma	checked	§4 p.28	Manin.complex_smoothed_split	hom-cheight-transport,transport-int	Integrability over a compactly carried bump and splitting of the smoothed sum
hom-cheight-error	reduction	checked	(4.7)	Manin.complexBumpError_of_real	hom-cheight-smoothed,family	The real estimate gives the complex one for a mean that splits
hom-cheight-term-real	lemma	checked	(15.1)	Manin.hom_height_term_ofReal	adelic-data	The class term for a real height test
hom-cheight-mean-real	lemma	checked	(4.4)	Manin.hom_height_mean_ofReal	adelic-data	The comparison mean for a real height test
hom-cheight-marginal	lemma	checked	(4.4)	Manin.hom_height_marginal_split	adelic-data	Split the integral over the character coordinates
hom-cheight-real-int	reduction	checked	(4.4)	Manin.hom_height_real_integrable	volume-integrable,marginal-cont,marginal-compact,adelic-data	Integrability over the open orbit for real height tests
hom-cheight-int	reduction	checked	(4.4)	Manin.hom_height_integrable	hom-cheight-real-int,hom-cheight-marginal,adelic-data	Integrability over the open orbit for complex height tests
hom-cheight-mean	reduction	checked	(4.4)	Manin.hom_height_mean_split	hom-cheight-real-int,hom-cheight-marginal,adelic-data	Split the comparison mean
hom-cheight-mean-bound	reduction	checked	(4.4)	Manin.hom_height_mean_bounded	hom-cheight-mean,adelic-bound,adelic-data	Uniform bound for the complex comparison mean
hom-cheight-term	reduction	checked	(15.1)	Manin.hom_height_term_split	hom-brauer-integrable,hom-cheight-marginal,marginal-cont,marginal-compact,hom-brauer-data,adelic-data	Split the term of each class
hom-cheight-brauer	reduction	checked	Proposition 15.1	Manin.hom_height_brauer_split	hom-brauer-adelic-split,hom-cheight-term,hom-cheight-mean,hom-brauer-data,adelic-data	Br_U sum as index times the mean plus the nonextending classes
hom-cheight-reduction	reduction	checked	Proposition 15.1	Manin.hom_height_brauer_reduction	hom-brauer-adelic-reduction,hom-cheight-term,hom-cheight-mean,hom-brauer-data,volume-ramified,adelic-data	Reduce the Br_U sum to the comparison mean for a complex height test
hom-cheight-orbit	reduction	checked	Lemma 13.3	Manin.hom_height_orbit_terms	hom-brauer-orbit-sum,hom-cheight-int,hom-brauer-data,hom-brauer-orbits,adelic-data	Orbit sum as the Br_U sum for a complex height test
hom-cheight-orbit-mean	reduction	checked	Proposition 15.1	Manin.hom_height_orbit_mean	hom-cheight-reduction,hom-cheight-orbit,hom-brauer-data,hom-brauer-orbits,volume-ramified,adelic-data	From the orbit sum to the comparison mean for a complex height test
hom-cheight-sum-mean	reduction	checked	Proposition 15.1	Manin.hom_height_sum_mean	hom-height-replace,hom-cheight-orbit-mean,h-period-equi,hom-period-inputs,hom-brauer-data,hom-brauer-orbits,volume-ramified,adelic-data	The unfolded sum with complex periods against the comparison mean
hom-cheight-bump	reduction	checked	(4.7)	Manin.hom_height_bumpError	hom-cheight-error,hom-cheight-mean,family,adelic-data	Real comparison estimate gives the complex one for the comparison mean
hom-cheight-compare	reduction	checked	(4.7)	Manin.hom_height_comparison	hom-cheight-bump,hom-period-compare,hom-period-inputs,hom-period-model,hom-bump-mean,hom-unfold-application,hom-brauer-data,hom-brauer-orbits,hom-index-one,volume-ramified,h-period-equi,family,adelic-data	Conditional estimate (4.7) in case H for complex height tests
hom-cheight-bounded	reduction	checked	Proposition 15.1	Manin.hom_height_smoothed_bounded	hom-cheight-smoothed,hom-period-bounded-sum,hom-period-inputs,hom-unfold-application,hom-brauer-data,hom-brauer-orbits,hom-period-model,ratios,bump,adelic-data	Uniform bound for the smoothed sums with a complex height test
hom-cheight-model	reduction	checked	Proposition 15.1	Manin.hom_model_height_mean	hom-height-model,hom-cheight-orbit-mean,hom-real-equidistribution,hom-measurable-lift,hom-period-inputs,hom-period-model,hom-brauer-data,hom-brauer-orbits,volume-ramified,adelic-data	The unfolded sum with quotient periods against the comparison mean
```

`error`, `h-openperiod-application`, `hom-unfold-application` and `hom-period-replace` stay `open`.

## Checks

Base: `ffd5a8c` on `manin/2612-37749-claude-hom-formalize`, Lean 4.19.0. From `manin/`, with `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 Manin/HomComparisonComplexHeight.lean
```

Exit code 0, no warnings. The same check on a copy followed by `#print axioms` for all 26 declarations also gave exit code 0. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

`lake build`, `check.py` and `Audit.lean` were **not** run: other Lean jobs were using the shared machine, and the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the proofs and was asked to fix the expected statements from the manuscript before reading the Lean file. The same lead session directed both.

**Lean file: pass, in two rounds.** The first round found no mathematical or Lean error, but one overclaim. `hom_height_smoothed_bounded` took a `SmoothingFamily`, which already contains a bound for the smoothed sums with φ = 1 and ψ ≥ 0, and the reviewer derived the conclusion from that bound alone. The theorem now lists only the hypotheses that its proof uses. The header was also completed.

The second round covered the exact Lean file published here (shasum `295a9c1e9744fa97e0835ba5a31dcf766577923a`) and repeated the Lean check and the axiom report. It also read this document without its last two sections. Its five notes on the document, among them a wrong register id, were then applied; the corrected text was not reviewed again.

As tests, the reviewer recovered the real estimate (4.7) from the complex one, and checked that a one-point model satisfies all hypotheses of `hom_height_comparison`, so they are not contradictory. That model has no boundary and does not test the limits. It is not part of this file.

Not reviewed: the proofs in the imported files, the existence of the data structures for an actual G and H, and the truth of the manuscript inputs.
