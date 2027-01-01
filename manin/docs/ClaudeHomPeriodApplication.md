# Corollary 14.6 and the periods in (15.1)

Issue: [rtakloo/formalization#8](https://github.com/rtakloo/formalization/issues/8). Lean file: [HomPeriodApplication.lean](../Manin/HomPeriodApplication.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`.

**This is a reduction. Corollary 14.6 and Proposition 15.1 are not proved unconditionally.** Theorem 14.4 and the geometric and volume inputs listed below are hypotheses.

**Bootstrap integration note.** The imported module and its final dependency rows are in `Manin.lean` and `Dependencies.tsv`; the proposal block below is historical. Integration corrected three proposed dependencies: `hom-period-multiplicity` requires `hom-brauer-norm`, `hom-period-sum-replace` requires `deep`, and `hom-period-compare` requires `hom-brauer-bump-error`. The final theorem types address real-valued periods; the manuscript's arbitrary complex test function requires a real/imaginary reduction. The abstract lower-integral step still requires measurable actual periods to identify it with the stated integral. The quotient period, absolute unfolding identity, stabilizer weights and Haar normalizations remain separate open applications.

## The claim being reduced

Corollary 14.6 (`coro:mean`, TeX 4553–4594): for a bounded box B and Ψ ∈ C_c([G]), as ⟨L, t⟩ → ∞ for every nonzero L in Eff(X),

Σ_z τ(G_z) ∫_{Ω_z} ∫_{ℝ^s} 1_{t+B}(u(y), a) · |𝒫_z(Ψ; y, a) − Ψ̄| da dν(y) → 0.

In the proof of Proposition 15.1 (TeX 4600–4648) it replaces the periods in (15.1) by one, because Ψ̄ = 1 for the periodized bump.

## What is proved from what

Theorem 14.4 concerns **sequences** of points at one fixed place. The corollary is an **integrated** statement, summed over all rational orbits. The file proves the passage:

1. `hom_period_uniform`: the contrary sequence argument. The sequential limit gives a threshold R such that the period is within ε of the mean as soon as every m_V(z, g) ≥ R. The sequence is indexed by this threshold and not by t. So countable generation of `deepFilter C` is not needed. The audit had listed it as a missing step.
2. `hom_period_good`: with (14.2), |c_V| ≤ R and integrality at v, the periods are uniformly close to the mean on the part of the box that is kept, for all orbits at once.
3. `hom_period_mean`: the discarded part has small mass by `exhaust` and `tight`, the multiplicity is bounded, and ε → 0. This is the corollary. It is stated with values in [0, ∞], so the sum is finite for all t far enough in the filter. No measurability of the period is assumed. Without it, `∫⁻` is only a lower integral; with `hP` it is the integral of the corollary.
4. `hom_orbit_box_bound`, `hom_box_integrable`, `hom_orbit_summable`: absolute convergence of the orbit sum and of both integrals, with a bound independent of t.
5. `hom_period_replace`, `hom_period_sum_replace`: the exchange of the limit with the sum and the integrals, for continuous φ and continuous compactly supported ψ.
6. `hom_period_bumpError`: this proves the hypothesis `hp` of `hom_brauer_bumpError`. In [the earlier report](ClaudeHomBridgeProgress.md) that hypothesis was equivalent to the conclusion, given the other inputs.
7. `hom_period_comparison`: (4.7) in case (H), with no replacement of periods assumed.

| Other theorem | Statement |
|---|---|
| `hom_orbit_majorant` | Sum of orbit integrals at most N times the integral of a common majorant |
| `hom_character_box` | The `da` integral over a translated box |
| `hom_orbit_multiplicity` | The bound #Br_U on the multiplicity, from (13.6) supplied as `horb` |
| `hom_period_function` | For one z, the function 𝒫_z(Ψ; y, a) exists, equals `homPeriod` at every lift g, and is bounded by sup‖Ψ‖ |
| `hom_period_sum_one` | With periods one, (15.1) is `homOrbitSum`: ∫da gives ψ_D, and translation by the last coordinates of t disappears |
| `hom_period_sum_bounded` | For bounded measurable periods, both integrals and the orbit sum in (15.1) converge absolutely, with a bound independent of t. This is the first assertion of Proposition 15.1 for the **right** side of (15.1) |
| `hom_class_pairing`, `hom_test_box`, `hom_test_measurable` | Coordinates and test functions |
| `hom_period_example_*` | One orbit on ℝ × ℝ with period min(1, e^(−u)) and limit 0. The period is visibly not constant, and no theorem states this. All hypotheses of `hom_period_mean` hold. It is not arithmetic, and it has c = 0 and a trivial place condition |

## Remaining inputs

| Hypothesis | Manuscript | Status |
|---|---|---|
| `hl : HomPeriodLimit` | Theorem 14.4, for each Ψ. The place v is fixed before the sequence | open, `h-period-equi` |
| `HomPeriodInputs.orbit` | Ω_z = z·G(𝔸) is measurable | open |
| `.lift` | Log_z is onto ℝ^s (TeX 3942). `hom_has_lift` gives it from this | open, in `hom-period-model` |
| `.lang` | Lang's theorem and smooth lifting: if y_v is integral, the derived stabilizer is split at v. Here `Pl` must be the set of good finite places outside S at which G and H are split. For all finite places the statement is false. `iso v z` also includes that G is split at v | open, no row |
| `.comparison` | Lemma 14.2, (14.2), uniform in z and g | open, no row |
| `.tight` | Lemma 14.2, the limit in R, uniform in t | open, no row |
| `.exhaust` | Chebotarev with Corollary 3.4: a place with loss O(1/q_v), uniform in t | open. The bound has rows `place-*`, the choice of place has none |
| `hL` | Lemma 14.1: each L_V is a nonzero effective class. V runs over a finite set | open, no row |
| `hb` in `hom_period_mean` | (3.1). In the adelic theorems it is the field `bounded` of `AdelicData` | open, `volume-bound` |
| `horb`, `hτ`, countable `O` | Lemma 13.3, (13.6) | open, proposed `hom-brauer-orbits` |
| `HomBrauerBridge`, `HomRamifiedLimit`, `H.index = 1` | see the earlier report | open |
| `hP` | (y, a) ↦ 𝒫_z(Ψ; y, a) is measurable. It is used for the Bochner integrals, and not in `hom_period_mean` | open, in `hom-period-model` |
| `hM` | Bounded periods. `hom_period_function` proves it at each z from bounded Ψ. Its bound depends only on Ψ, so one M serves all z. It does not give `hP` | proved, given the data of `HomPeriod` at each z |
| `hm` | The mean of Ψ_μ over [G] is one: unfolding, and τ(G) = 1 | open, no row; proposed `hom-bump-mean` |
| `hu` | (15.1) with the periods **present**: (13.8) and Proposition 13.1, for each bump and each pair of tests | open, `hom-unfold-application` and (13.8) |
| `AdelicData`, `SmoothingFamily` | §§1–4. The field `bounded` of `SmoothingFamily` already assumes the uniform bound for the smoothed counts | assumed |

`hl` and `hu` are separate from the conclusion. `hl` is pointwise and has no sum, integral or uniformity in the orbit. `hu` is an exact identity at each t, and contains no limit. The number `mean μ` is not identified in Lean with an integral over [G]. It occurs as the limit in `hl` and in `hm`.

## Limits

1. `P μ` is a function of (y, a) that satisfies the stated hypotheses. The theorems do not build it from the actual stabilizers. `hom_period_function` does this for one z from the abstract data of `HomPeriod`.
2. The function `h V z g` is m_V, and `c V` is c_V, by name only. Their definitions (14.1) and TeX 4256–4260 are not formalized.
3. The convergence in `hom_period_mean` is for a fixed Ψ and a fixed box. No uniformity in the bump is claimed, and none is needed.
4. `hom_period_sum_bounded` bounds the right side of (15.1). The bound for the smoothed counts needs `hu` and also the nonnegative form of (13.8) and (13.4), for the summability and integrability in `SmoothedBound`.

## Proposed integration (not made)

Import line for `Manin.lean`, after `Manin.HomBrauerBridge`:

```lean
import Manin.HomPeriodApplication
```

Register rows (id, kind, status, source, lean, requires, description; tab separated). They use the ids proposed in the earlier report:

```
hom-period-inputs	data	open	Lemmas 14.1–14.2	Manin.HomPeriodInputs	geometry,hom-period-model,place-uniform	Orbits, lifts, Lang, the comparison (14.2), tightness of c_V, the choice of a split place and nonzero effective L_V
hom-bump-mean	data	open	§4	-	geometry	Mean one of the periodized bump by unfolding and Tamagawa number one
hom-period-uniform	lemma	checked	Corollary 14.6	Manin.hom_period_uniform	-	Uniform convergence of the periods from the sequential limit at a fixed place
hom-period-good	reduction	checked	Corollary 14.6	Manin.hom_period_good	hom-period-uniform,hom-period-inputs,h-period-equi	Uniform convergence on the part of the box which is kept
hom-orbit-majorant	lemma	checked	Corollary 14.6	Manin.hom_orbit_majorant	-	Bound a weighted orbit sum by the multiplicity and a common majorant
hom-character-box	lemma	checked	Corollary 14.6	Manin.hom_character_box	-	Bound the character integral over a translated box
hom-period-multiplicity	reduction	checked	Corollary 14.6	Manin.hom_orbit_multiplicity	hom-brauer-data,hom-brauer-orbits	Bound the orbit multiplicity by the order of Br_U
hom-period-mean	reduction	checked	Corollary 14.6	Manin.hom_period_mean	hom-period-good,hom-orbit-majorant,hom-character-box,volume-bound,hom-period-multiplicity	Integrated deviation of the periods over all orbits tends to zero
hom-box-integrable	lemma	checked	(15.1)	Manin.hom_box_integrable	hom-character-box	Integrability of bounded functions supported in a translated box
hom-orbit-summable	lemma	checked	(15.1)	Manin.hom_orbit_summable	-	Absolute convergence of an orbit sum from its iterated absolute integrals
hom-orbit-box-bound	lemma	checked	(15.1)	Manin.hom_orbit_box_bound	hom-orbit-majorant,hom-character-box,hom-orbit-summable,volume-bound	Bound orbit sums over translated boxes uniformly in the center
hom-period-replace-box	reduction	checked	Corollary 14.6	Manin.hom_period_replace	hom-period-mean,hom-box-integrable,hom-orbit-summable,hom-orbit-box-bound	Exchange the period limit with the orbit sum and both integrals
hom-period-function	lemma	checked	(13.3)	Manin.hom_period_function	hom-period-eq,hom-period-bounded	Define the period as a bounded function of the orbit and character coordinates
hom-class-pairing	lemma	checked	§1	Manin.hom_class_pairing	adelic-data	Evaluate a divisor class in the height coordinates
hom-test-box	lemma	checked	(15.1)	Manin.hom_test_box	-	Bound the test functions and their support in a translated box
hom-test-measurable	lemma	checked	(15.1)	Manin.hom_test_measurable	adelic-data	Joint measurability of the test functions
hom-period-one	lemma	checked	(15.1)	Manin.hom_period_sum_one	adelic-data	Integrate out the character coordinates when the periods are one
hom-period-bounded-sum	reduction	checked	(15.1)	Manin.hom_period_sum_bounded	hom-period-inputs,hom-period-multiplicity,hom-orbit-box-bound,hom-box-integrable,hom-test-box,hom-test-measurable,adelic-data	Absolute convergence and uniform bound for the unfolded sum
hom-period-sum-replace	reduction	checked	Proposition 15.1	Manin.hom_period_sum_replace	hom-period-replace-box,hom-period-multiplicity,hom-class-pairing,hom-test-box,hom-test-measurable,hom-period-one,adelic-data	Replace the periods by their mean for one test on the quotient
hom-period-bump	reduction	checked	Proposition 15.1	Manin.hom_period_bumpError	hom-period-sum-replace,hom-bump-mean,hom-unfold-application,adelic-data,family	Replace the periods by one for each fixed bump
hom-period-compare	reduction	checked	(4.7)	Manin.hom_period_comparison	hom-period-bump,hom-brauer-bump,hom-index-one,volume-ramified	Comparison estimate in case (H) from the unfolded identity
hom-period-example-inputs	lemma	checked	Corollary 14.6	Manin.hom_period_example_inputs	-	Geometric inputs for one orbit on the plane
hom-period-example-limit	lemma	checked	Corollary 14.6	Manin.hom_period_example_limit	-	Sequential limit for the example
hom-period-example-mean	lemma	checked	Corollary 14.6	Manin.hom_period_example_mean	hom-period-mean,hom-period-example-inputs,hom-period-example-limit	Apply the integrated limit to the example
```

These rows cover all 22 theorems of this file. `check.py` requires a checked row for every theorem of an imported module. The block proposed for `HomBrauerBridge.lean` in the earlier report covers only 5 of its 36 theorems, so the integrator must complete it first.

`hom_period_mean` takes any finite multiplicity bound `hN`; the row `hom-period-multiplicity` is its intended source. So the example, which is unconditional, appears in the graph to depend on open rows.

The proposed row `hom-period-replace` stays `open` until the inputs above are supplied. It should require `hom-period-bump`. `h-openperiod-application` should require `hom-period-compare` and also stays `open`.

## Checks

Base: `ac435c4` on `manin/2612-37749-claude-hom-formalize`. In `manin/`, with Lean 4.19.0 and `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 -o .lake/build/lib/lean/Manin/HomBrauerBridge.olean Manin/HomBrauerBridge.lean
lean -j1 -o .lake/build/lib/lean/Manin/HomPeriodApplication.olean Manin/HomPeriodApplication.lean
```

Both gave exit code 0, the second with no warnings. `#print axioms` on all 27 declarations reports only `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`. Other imported project files were read from existing compiled copies. `lake build`, `check.py` and `Audit.lean` were **not** run: other Lean processes were running on the machine, and `check.py` rejects modules that are not yet imported and registered.

## Review

The reviewer was a separate agent that wrote none of the proofs and derived the quantifiers from the manuscript before reading the file. The same lead session directed both.

**Verdict: pass.** The first round passed with notes and found no mathematical error. Its eight findings were addressed. The main change is that `hom_period_sum_bounded` now assumes measurable periods and also concludes integrability of both integrals. The second round repeated the Lean check on a byte-identical copy of the final file (shasum `90fa45a06470347b720f85f2bbd0bb25c2e52f71`), with exit code 0, no warnings and the same axioms. Its three optional points on the register rows were then applied to this document.

The cited results (Theorem 14.4, Lemmas 13.3, 14.1 and 14.2, Corollary 3.4, Chebotarev) were read for their statements and quantifiers only. Their proofs were not reviewed.
