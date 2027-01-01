# The two Brauer groups between Lemma 13.3 and Proposition 15.1

Issue: [rtakloo/formalization#6](https://github.com/rtakloo/formalization/issues/6). Lean file: [HomBrauerBridge.lean](../Manin/HomBrauerBridge.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. It answers finding H-8, and part of H-7, of the audit of §§13–15 (`HomogeneousAudit.md`).

**Proposition 15.1 is not formalized by this file.** Nor are Lemma 13.3, Corollary 14.6 or Proposition 3.1. They enter as hypotheses.

## Where the normalization comes from

| Place | What the paper has | Consequence |
|---|---|---|
| §2, p. 21, TeX 1245–1253 | Br_U = Br(U)/Br(F) contains Br_X = Br(X)/Br(F). Representatives vanish at the distinguished rational point, and e_b is the product of the local evaluations | Both groups are quotients by Br(F). `BU`, `BX` are these quotients, not Br(U) and Br(X) |
| Lemma 2.1, (2.5), p. 21, TeX 1257–1276 | The sum of e_b over Br_X is β(X) times the indicator of X(𝔸)^Br, and β(X) = #Br_X | β enters here only |
| Lemma 13.3, (13.6), p. 67, TeX 4081–4087 | Σ_z τ(G_z)·1_{Ω_z}(y) = Σ_{b ∈ Br_U} e_b(y) on U(𝔸) | No factor 1/#Br_U and no β. The Tamagawa numbers are on the orbit side |
| Proof of Lemma 13.3, (13.7), TeX 4118–4149 | On the support, τ(G_z) times the number of rational orbits is #Pic(H) = #Br_U | The common value is the order of the **larger** group |
| Corollary 14.6, p. 75, TeX 4553–4565 | The weight is Σ_z τ(G_z) ∫_{Ω_z}. The proof uses only that the multiplicity is at most #Br_U | Same normalization, no division by a group order |
| (15.1) and the next display, p. 76, TeX 4618–4637 | After the periods are replaced by one, S_{t,f} = Σ_{b ∈ Br_U} ∫ φ e_b ψ_D(u − t_D) dν + o(1) | Coefficient one on each class |
| End of the proof, TeX 4638–4647, with (4.4), p. 28 | Classes outside Br_X give o(1). By (2.5) the rest is β(X) ∫ over U(𝔸) ∩ X(𝔸)^Br. The mean (4.4) has the factor β(X)/i_U, and i_U = 1 | The factor #Br_U never appears in the main term. It is replaced by β = #Br_X |

So the total is #Br_U on the Brauer set of U, and its limit is #Br_X times an integral over the larger set ξ⁻¹(X(𝔸)^Br). These agree only because the other classes cancel in the limit. The main scale of Proposition 3.1 is one: the exponential has already been absorbed in H(z·g)⁻¹. `hom_brauer_limit_iff` allows any scale.

Issue #6 speaks of a negligible-complement estimate. Here that means the classes of Br_U outside Br_X, whose terms vanish in the limit. It does not mean the complement of U(𝔸) in X(𝔸): when the boundary is nonempty, U(𝔸) itself has ω_H-measure zero, and ν is a different measure.

## Definitions

| Name | Meaning |
|---|---|
| `HomBrauerBridge evU evX ξ j` | `evU` on `Y` = U(𝔸): value one at 0, multiplicative in the class, measurable. `evX` on `A` = X(𝔸): `BrauerEvaluations`, so continuous. `j : BX →+ BU` injective, with `evU (j c) y = evX c (ξ y)` |
| `homNonextending j` | The classes of `BU` outside the range of `j`. The name means "not in Br_X". No statement about continuity is built in |
| `homWindow ν ξ u e φ g t` | ∫ φ(ξ y)·e(y)·g(u(y) − t) dν |
| `HomRamifiedLimit evU j ν ξ u` | For every b outside the range of `j`, then every continuous φ and every continuous compactly supported real g, `homWindow` tends to 0 along `atTop`. On `Fin r → ℝ` this is t_j → +∞ for all j |
| `homAdelicTerm H e φ g t` | `homWindow` for `AdelicData`, with ψ_D = `heightMarginal` and t_D = `(H.chart t).1` |
| `homOrbitSum H τ Ω φ g t` | Σ_z τ(z) ∫_{Ω_z} φ·ψ_D(u − t_D) dν, that is (15.1) with the periods equal to one |

## Theorems

**Finite sums** (any `f : BU → M`)

| Theorem | Statement |
|---|---|
| `hom_brauer_sum_split` | Σ_{BU} f = Σ_{BX} f∘j + Σ over the other classes |
| `hom_brauer_card` | #BU = #BX · [BU : j(BX)] |
| `hom_brauer_norm_sub_le` | The norm of the difference is at most the sum of the norms of the other terms. No limit |
| `hom_brauer_isLittleO`, `hom_brauer_limit_iff` | For any filter and real scale s, if each other term is o(s), then the two sums divided by s have the same limits |

**On the open orbit**

| Theorem | Statement |
|---|---|
| `hom_brauer_norm` | ‖e_b(y)‖ = 1. This is derived, so no bound is assumed |
| `hom_brauer_eval_sum`, `hom_brauer_average` | Σ_{BU} e_b is #BU times the indicator of the Brauer set of U; divided by #BU it is the indicator |
| `hom_brauer_eval_split` | The same sum is #BX on ξ⁻¹ of the Brauer set of X, plus the other classes |
| `hom_brauer_set_subset` | The Brauer set of U lies in ξ⁻¹ of the Brauer set of X. The converse is not claimed |
| `hom_brauer_measurableSet` | The Brauer set of U is measurable |
| `hom_brauer_orbit_sum` | (13.6), given as `horb`, integrated against an integrable f: Σ_z τ(z) ∫_{Ω_z} f dν = Σ_b ∫ f e_b dν, with convergence of the sum over z |

**Translated windows** (with `VolumeBoxBound`)

| Theorem | Statement |
|---|---|
| `hom_brauer_integrable`, `hom_brauer_bounded` | Every class gives an integrable function, and one bound holds for all classes and centers |
| `hom_brauer_push` | An extending term is the integral of φ·evX c·g(· − t) against the image of ν in X(𝔸) × W |
| `hom_brauer_extending_sum` | The extending terms sum to #BX · ∫ over ξ⁻¹ of the Brauer set of X |
| `hom_brauer_window_split`, `hom_brauer_window_error` | Exact splitting and error bound at each t |
| `hom_brauer_window_reduction` | Given `HomRamifiedLimit`, the BU sum minus the BX main term tends to 0 |
| `hom_brauer_window_limit` | Given `UntwistedLimit` too, the BU sum tends to #BX · ∫_{Brauer set of X} φ dω · ∫ g dw |

**The comparison mean (4.4) and the estimate (4.7)**

| Theorem | Statement |
|---|---|
| `hom_brauer_comparisonMean` | The BX terms sum to `H.index * comparisonMean H φ g t`. The types allow this without a further identification. β = #Br_X is the field `card` of `AdelicData` |
| `hom_brauer_adelic_split`, `hom_brauer_adelic_reduction` | The same for the BU sum, with the other classes as exact error, and the limit 0 along `deepFilter C` |
| `hom_brauer_orbit_terms` | `homOrbitSum` equals the BU sum, given `horb` |
| `hom_brauer_bumpError` | If `BumpError` holds against `homOrbitSum`, then it holds against `comparisonMean H`. This is the input of `movingFormula4_of_adelicComparison` |

**Example.** `Y = ℝ × Bool` with half of Lebesgue measure on each line, `A` its one-point compactification, `BU = ZMod 2`, `BX` trivial, `u` the first coordinate, and the sign of the line as the nontrivial class. `hom_brauer_example_strict` says that this class is outside the range of `j`. `hom_brauer_example_discontinuous` says that no continuous function on `A` restricts to it. `hom_brauer_example_bridge`, `_box`, `_untwisted` and `_ramified` prove the four hypotheses of `hom_brauer_window_limit`, and `_limit` applies it. The example is not arithmetic. It tests the window statements only, and not `AdelicData` or `hom_brauer_bumpError`.

## Hypotheses and the steps they stand for

| Hypothesis | Manuscript step | Status |
|---|---|---|
| `BU` finite | Lemma 13.3, for connected H (Colliot-Thélène–Xu, Proposition 2.10(ii)). §2 does not assume it in general | open |
| `unit`, `mul` | Representatives vanish at the base point; the invariant map is additive | open |
| `measurable` | Local evaluations are locally constant on U(F_v), and almost all are trivial on integral points | open |
| `classes` | Lemma 2.1: Br_X is finite with continuous evaluations on X(𝔸) | open, row `brauer-eval` |
| `injective`, `compat` | Br(X) → Br(U) is injective for smooth X, also modulo Br(F), since a class whose restriction is constant is that constant; evaluation commutes with restriction | open, geometric comparison |
| `horb` (with `hτ`, `hΩ`, countability of the orbits) | Lemma 13.3, (13.6), for every y in U(𝔸). Ω_z is an adelic orbit | open, no row |
| `HomRamifiedLimit` | Proposition 3.1, second case | open, row `volume-ramified` |
| `UntwistedLimit`, `VolumeBoxBound` | Proposition 3.1, first case for the trivial class, and (3.1) | fields of `AdelicData` |
| `H.card` | β(X) = #Br_X, Lemma 2.1 | open, row `brauer-id` |
| Other fields of `AdelicData`: `restricted`, `chart`, `boundary`, `effective`, `lattice`, `index_pos` | The measure ω_H restricted to the Brauer set, the coordinates of §1, (1.5), and the lattice normalization of dt | assumed, row `adelic-data` |
| `F : SmoothingFamily` in `hom_brauer_bumpError` | The smoothing bumps of §4 (Proposition 4.3), used in §15. Its field `bounded` already assumes the uniform bound for the smoothed counts, which belongs to the first assertion of Proposition 15.1 | assumed, row `family` |
| `hi : H.index = 1` | i_U = 1, TeX 4646. In case (H) the group X*(G) is zero and X*(H) is torsion-free. It also fixes `da` (finding H-9) | open, proposed row `hom-index-one` |
| `hp` in `hom_brauer_bumpError` | For each bump and pair of tests: the smoothed sum equals (15.1), by (13.8) and (13.4) with Fubini in `a` and absolute convergence, and Corollary 14.6 with ∫Ψ = 1 replaces the periods by one | open, no row |

`hp` still contains the analytic content of §§13–14. It compares with the sum over rational orbits and does not mention Br_X. But given `horb`, `hr` and `hi`, it is **equivalent** to the conclusion, by `hom_brauer_adelic_reduction`. So `hom_brauer_bumpError` only moves (4.7) from the comparison mean to the orbit sum. The analytic work is still to be done in `hp`.

## Missing applications

1. Construct Br_U, Br_X, the evaluations and `j` for the actual varieties, and prove `HomBrauerBridge`.
2. Prove (13.6). This needs the orbit criterion, the Hasse principle and the mass formula.
3. Prove `HomRamifiedLimit` from the residue argument. `tendsto_field_zero_of_purity` (row `fields-purity`) is the candidate. Its conclusion is the limit needed for one class, with f(y) = φ(ξ y)·e_b(y) and ψ = g as a complex function. Its hypotheses have not been checked for U(𝔸) here.
4. Supply `hp`: unfold, insert (13.4), justify Fubini in `a` and absolute convergence, apply Corollary 14.6, and translate `da` by t_U.
5. The uniform bound in Proposition 15.1 is the field `bounded` of `SmoothingFamily`. `hom_brauer_bounded` bounds the integrals in the Br_U sum, but the passage from (15.1) is not done.
6. `HomRamifiedLimit` takes real g, like `UntwistedLimit`. A complex ψ needs its real and imaginary parts.

## Proposed integration (not made)

Import line for `Manin.lean`:

```lean
import Manin.HomBrauerBridge
```

Register rows (tab separated, in the order id, kind, status, source, lean, requires, description):

```
hom-brauer-data	data	open	Lemma 13.3	Manin.HomBrauerBridge	brauer-eval	Finite Br_U with measurable evaluations on U(A), restriction of Br_X and compatibility
hom-brauer-orbits	paper	open	Lemma 13.3	-	geometry,hom-brauer-data	Orbit identity (13.6) with the Tamagawa numbers of the stabilizers
hom-period-replace	paper	open	Corollary 14.6	-	h-period-equi,hom-unfold-application,hom-brauer-orbits,volume-bound	Replace the periods in (15.1) by one for each fixed bump
hom-index-one	data	open	Proposition 15.1	-	adelic-data	Show i_U = 1 in case (H), with da normalized as in Section 13
hom-brauer-split	lemma	checked	Proposition 15.1	Manin.hom_brauer_sum_split	-	Split a sum over Br_U into the classes of Br_X and the others
hom-brauer-orbit-sum	reduction	checked	Lemma 13.3	Manin.hom_brauer_orbit_sum	hom-brauer-data,hom-brauer-orbits,brauer-sum	Integrate the supplied orbit identity against an integrable function
hom-brauer-window	reduction	checked	Proposition 15.1	Manin.hom_brauer_window_limit	hom-brauer-split,hom-brauer-data,brauer-box,volume-ramified,volume-zero	Limit of the Br_U sum from both halves of Proposition 3.1
hom-brauer-mean	reduction	checked	(4.4)	Manin.hom_brauer_comparisonMean	hom-brauer-data,brauer-box,adelic-data	Identify the Br_X part with the comparison mean times the index
hom-brauer-bump	reduction	checked	(4.7)	Manin.hom_brauer_bumpError	hom-brauer-orbit-sum,hom-brauer-mean,hom-period-replace,hom-index-one,volume-ramified,adelic-data,family	Reduce (4.7) in case (H) to the orbit sum with periods one
```

`h-openperiod-application` should then require `hom-brauer-bump`, and stay `open`.

## Checks

The author's direct Lean 4.19.0 check of the file gave exit code 0, with no error or warning. `#print axioms` on all 36 public theorems reports only `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`. The imported project files were read from existing compiled copies. A full build and `check.py` were not run.

## Review

Base: bootstrap `e9f561b`. The proofs were written by one Opus agent and reviewed by another, which wrote none of them and derived the normalizations and quantifiers from the manuscript before reading the file. The same lead session directed both.

**Verdict: pass with notes.** No mathematical error was found. The reviewer confirmed that the groups, the coefficients, β, i_U = 1, the form of Proposition 3.1 and the order of limits (bump, tests, then t → ∞) agree with the manuscript, and that the example satisfies every hypothesis of `hom_brauer_window_limit`. The reviewer's Lean check gave exit code 0 with no warnings, and `#print axioms` on 44 declarations reports only `propext`, `Classical.choice` and `Quot.sound`.

The eight minor notes were about this document and one docstring. The lead made the corrections: the equivalence of `hp` with the conclusion, the reason for injectivity, the missing rows for `SmoothingFamily` and `AdelicData`, the register row for i_U = 1, the Fubini step, the docstring of `homAdelicTerm`, the meaning of the negligible complement, and the base commit.

## Bootstrap integration review

A separate reviewer on the bootstrap checkout confirmed the finite-sum normalization and conditional type of the bridge. The type `HomBrauerBridge` contains the zero-class evaluation law, not a distinguished geometric base point or injectivity of `ξ`; those belong to the eventual application. The hypothesis `H.index = 1` alone does not normalize `da`: the actual `dt`, `dw`, character basis, `H.lattice`, and their §13 Haar comparison must also be supplied. The `hp` premise of `hom_brauer_bumpError` carries the still-open analytic comparison, and `F.bounded` already contains a uniform bound. `hom_brauer_bounded` concerns totalized integrals until paired with `hom_brauer_integrable`. The proposed five checked register rows above were a handoff sketch; bootstrap registers every public theorem separately. The example's measurable-space instances were made noncomputable to eliminate generated compilation axioms, and the Borel instance was made private to keep the public theorem register focused on the bridge; the focused module audit then reported only `propext`, `Quot.sound`, and `Classical.choice`.
