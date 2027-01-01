# The replacement in (15.1) for a complex height test

Issue: [rtakloo/formalization#16](https://github.com/rtakloo/formalization/issues/16). Lean file: [HomPeriodComplexHeight.lean](../Manin/HomPeriodComplexHeight.lean). It continues [the report for complex Ψ](ClaudeHomPeriodComplex.md). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`.

**This is a reduction. Corollary 14.6 and Proposition 15.1 are not proved unconditionally.** Theorem 14.4 for real test functions on [G], the geometric and volume inputs, the orbit identity (13.6) and the data of the quotient periods are hypotheses. The unfolded identity (15.1) is not proved and not used.

## The claim

The manuscript takes ψ ∈ C_c with complex values (TeX 401–408), and uses it in (15.1) and Proposition 15.1 (TeX 4598–4665). `HomPeriodComplex.lean` allows complex Ψ and φ, but needs a real height test. Here ψ is an arbitrary continuous compactly supported complex function.

## What is proved

| Declaration | Statement |
|---|---|
| `homHeightSum` | The sum (15.1) for complex P, φ and ψ |
| `homHeightOrbitSum` | The orbit sum without periods, with ψ_D(w) = ∫ ψ(w, a) da at w = u(y) − t_D |
| `hom_height_sum_ofReal`, `hom_height_orbit_ofReal` | For real ψ these are `homComplexSum` and `homOrbitSum` |
| `hom_height_sum_one` | With P = 1 the first sum is the second. This uses invariance of da and no integrability |
| `hom_height_sum_split` | For each t: integrability in a, integrability over each orbit, summability over the orbits, a bound independent of t, and the splitting into the sums for Re ψ and Im ψ |
| `hom_height_sum_abs` | Absolute convergence with the norm inside both integrals: integrability of the norm in a and over each orbit, summability over the orbits, and a bound for the sum independent of t |
| `hom_height_orbit_split` | The same splitting for the orbit sum without periods |
| `hom_height_sum_replace` | For bounded measurable complex periods P with limits Re m and Im m of the two parts, the sum with P minus m times the orbit sum tends to zero along `deepFilter C` |
| `hom_model_height_replace` | The same for the quotient periods 𝒫_z(Ψ) of a complex Ψ ∈ C_c([G]), with m = ∫Ψ |

## How the decomposition works

The sums for Re ψ and Im ψ have the same P (so the same Ψ), m, φ, weights τ(G_z), orbits Ω_z, height chart and center t. Only the height test changes. `hom_complex_sum_bounded`, applied to each part, gives the integrability and summability needed to add the two integrals and the two series. The splitting is therefore a conclusion. The two replacement limits come from `hom_complex_sum_replace`, or from `hom_model_sum_replace` for quotient periods, and are added with the factor i.

Each part has its own support box inside `hom_complex_sum_bounded` and `hom_complex_sum_replace`. The supports of Re ψ and Im ψ lie in the support of ψ, but no common radius is stated.

## Hypotheses

| Hypothesis | Use | Status |
|---|---|---|
| ψ continuous with compact support, φ continuous | Gives measurable, bounded tests supported in one translated box | as in the manuscript |
| `hP`: each P_z is jointly measurable in (y, a) | Integrability. In `hom_model_height_replace` it is proved from `HomMeasurableLift` | hypothesis for general P |
| `hM`: P_z is bounded at all (z·g, a_z(g)) | Absolute convergence. In `hom_model_height_replace` it is proved from the bound for Ψ | hypothesis for general P |
| `hi : HomPeriodInputs`, `hL` | Lemmas 14.1 and 14.2, Lang's theorem, Chebotarev with Corollary 3.4. The splitting uses only `orbit` and `lift` | open, `hom-period-inputs` |
| `hl : HomRealEquidistribution` | Theorem 14.4 for real tests on [G] | open, `hom-real-equidistribution` (proposed), `h-period-equi` |
| `HomPeriodModel`, `HomMeasurableLift`, `hp`, `dx` | The quotient [G_z]¹, measurable lifts, the projection to [G] and its measure | open, `hom-period-model`, `hom-measurable-lift` (proposed) |
| `hb`, `horb`, `hτ` | Br_U evaluations, the orbit identity (13.6), nonnegative weights | open, `hom-brauer-data`, `hom-brauer-orbits` |
| `AdelicData` | Contains the volume bound (3.1) | open, `adelic-data` |

Apart from the first row, none of these mentions a complex height test.

In Lean, C is any set of classes. For C = Eff(X) the filter `deepFilter C` is the limit in the manuscript. For a set containing L and −L with L ≠ 0 the filter is trivial and the limits say nothing.

## Limits

1. Both sides of the replacement are on the unfolded side. That the smoothed sum equals `homHeightSum` is the open row `hom-unfold-application`.
2. The step from the orbit sum to the comparison mean (`hom_brauer_adelic_reduction`, `BumpError`, `comparisonMean`) is still formalized only for real ψ. So (4.7) for complex ψ is not stated here.
3. Ψ, φ and ψ are fixed. No uniformity in them is claimed.
4. The bump of §4 is real and nonnegative. Proposition 15.1 needs the complex ψ, but not a complex Ψ.
5. There is no example for which all hypotheses of `hom_model_height_replace` are proved. In particular `AdelicData` is not instantiated.

## Proposed integration (not made)

Import line for `Manin.lean`, after `Manin.HomPeriodComplex`. That module is also not yet in the bootstrap branch (checked at `8045817`), and must be integrated first.

```lean
import Manin.HomPeriodComplexHeight
```

Register rows (id, kind, status, source, lean, requires, description; tab separated). Ids `hom-complex-*`, `hom-model-*`, `hom-real-equidistribution` and `hom-measurable-lift` are those proposed in [the previous report](ClaudeHomPeriodComplex.md).

```
hom-height-sum-real	lemma	checked	(15.1)	Manin.hom_height_sum_ofReal	adelic-data	The unfolded sum for a real height test
hom-height-orbit-real	lemma	checked	(15.1)	Manin.hom_height_orbit_ofReal	adelic-data	The orbit sum for a real height test
hom-height-one	lemma	checked	(15.1)	Manin.hom_height_sum_one	adelic-data	Integrate out character coordinates for a complex height test
hom-height-split	reduction	checked	(15.1)	Manin.hom_height_sum_split	hom-complex-sum-bounded,hom-period-inputs,hom-brauer-data,hom-brauer-orbits,adelic-data	Convergence of the iterated integrals, absolute summability, uniform bound and splitting for a complex height test
hom-height-abs	reduction	checked	(15.1)	Manin.hom_height_sum_abs	hom-height-split,hom-period-inputs,hom-brauer-data,hom-brauer-orbits,adelic-data	Absolute convergence with the norm inside both integrals and a uniform bound
hom-height-orbit-split	reduction	checked	(15.1)	Manin.hom_height_orbit_split	hom-height-split,hom-height-one,hom-height-sum-real,hom-height-orbit-real,hom-period-inputs,hom-brauer-data,hom-brauer-orbits,adelic-data	Split the orbit sum without periods for a complex height test
hom-height-replace	reduction	checked	Proposition 15.1	Manin.hom_height_sum_replace	hom-complex-sum-replace,hom-height-split,hom-height-orbit-split,hom-period-inputs,hom-brauer-data,hom-brauer-orbits,adelic-data	Replace complex periods by their mean for a complex height test
hom-height-model	reduction	checked	Proposition 15.1	Manin.hom_model_height_replace	hom-complex-model-sum,hom-height-split,hom-height-orbit-split,hom-model-measurable,hom-model-bound,hom-real-equidistribution,hom-measurable-lift,hom-period-inputs,hom-brauer-data,hom-brauer-orbits,hom-period-model,adelic-data	Replace quotient periods by the mean for complex tests on both sides
```

These rows cover all eight theorems. `hom-period-replace` and `h-openperiod-application` stay `open`.

## Checks

Base: `824b56d` on `manin/2612-37749-claude-hom-formalize`. In `manin/`, with Lean 4.19.0:

```
lake build Manin.HomPeriodComplexHeight
```

Exit code 0; only this module had to be compiled. A direct check, `lean -j1` with `LEAN_PATH` set to the compiled packages and project files, on a copy of the file followed by `#print axioms` for all ten declarations, gave exit code 0 and no warnings. Each declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

The full `lake build` was **not** run, because another Lean job was running on the shared machine. Its default target does not import this module. `check.py` and `Audit.lean` were **not** run: the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the proofs and was asked to read the manuscript statements before the Lean types. The same lead session directed both.

**Verdict: pass with notes, in two rounds.** Neither round found a mathematical, type or axiom error. After the first, the header was completed and `hom_height_sum_abs` was added, because the splitting theorem does not put the norm inside the integrals. The reviewer had proved a weaker form of this as a test, by the same substitution of norms.

The second round covered the exact Lean file published here (shasum `68f15e86803c6ed541eb78a92ee7ac5595002806`), repeated the Lean check and the axiom report, and read this document without its last two sections. Its four notes on this document were then applied. Its fifth, a docstring line of more than 100 characters, was left so that the reviewed file is unchanged.

Not reviewed: the proofs in the imported files, and the truth of Theorem 14.4 and the other manuscript inputs.
