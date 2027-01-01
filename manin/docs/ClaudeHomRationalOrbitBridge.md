# Rational orbits and stabilizer cosets for §13

Issue: [rtakloo/formalization#40](https://github.com/rtakloo/formalization/issues/40). Lean file: [HomRationalOrbitBridge.lean](../Manin/HomRationalOrbitBridge.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. The target is the structure `HomRationalOrbits` of [HomSmoothedUnfolding.lean](../Manin/HomSmoothedUnfolding.lean).

**Result.** `HomRationalOrbits` holds for every right action of G(F) on U(F), with index set U(F)/G(F). No other hypothesis is needed. The index set is also identified with ker(H¹(F, H) → H¹(F, G)). This is proved from the Galois action on U(F̄) and G(F̄), and is not taken from the literature.

**Not done.** The number-field instance was not built. There is no Lean object here for the variety U, the group G over F, its adelic points, or the action of Gal(F̄/F) on U(F̄).

## The claim

In §13 the group acts on the right. The manuscript says that the orbit of z under G(F) is parametrized by G_z(F)\G(F) (TeX 3756–3757), and that it sums over all rational orbits (TeX 3774). The smoothed sum is thus first a sum over z ∈ U(F)/G(F) (TeX 4606–4634) and then, by (13.8), over γ ∈ G_z(F)\G(F) (TeX 4153–4165). In the proof of (13.8) representatives γ of the cosets are fixed.

In Step 2 of Lemma 13.3 (TeX 4111–4119) the rational orbits inside one adelic orbit Ω_z are parametrized by ker¹(F, G_z).

| Manuscript | Lean |
|---|---|
| z·g | `op g • z`, an action of the opposite group |
| G_z(F) | `homRobStab Γ z`, a subgroup of the ambient group G(𝔸) |
| G_z(F)\G(F) | `HomRobCosets Γ (homRobStab Γ z)`, the classes of γ ~ γ' when γ'γ⁻¹ ∈ G_z(F) |
| U(F)/G(F) | `MulAction.orbitRel.Quotient Γᵐᵒᵖ P` |
| z ∈ U(F)/G(F) as a point | `z.out`, one chosen point of the orbit |
| Ω_z ∩ U(F), modulo G(F) | the fiber of `homRobAdelic` over the orbit of z |

The orientation is that of `HomRationalOrbits`. With left cosets γG_z(F) the map to z·γ would not be well defined.

## The proof

1. **Stabilizers.** z·γ = z·γ' exactly when γ'γ⁻¹ ∈ G_z(F). If U(F) → U(𝔸) is injective and equivariant, then G_z(F) = G_z(𝔸) ∩ G(F). Another representative z·γ has the stabilizer γ⁻¹G_z(F)γ.
2. **Representatives.** A family z_i gives `HomRationalOrbits` if and only if i ↦ z_i·G(F) is a bijection onto U(F)/G(F). So every orbit must be met, and none twice. Choosing one point in each orbit gives the instance.
3. **Sums.** U(F) is the disjoint union of the sets G_z(F)\G(F). This gives the double sum, for values in [0, ∞] and for absolutely convergent complex sums.
4. **The size of the stabilizer.** Σ_{γ ∈ G(F)} f(z·γ) = #G_z(F) · Σ_{γ ∈ G_z(F)\G(F)} f(z·γ), for values in [0, ∞] and with #G_z(F) = ∞ allowed. If G_z(F) is infinite and f(z·γ) ≠ 0 for some γ, the sum over the group does not converge.
5. **Cohomology.** Fix o ∈ U(F) with stabilizer H. For x = o·a with a ∈ G(F̄) the cocycle is σ ↦ aσ(a)⁻¹, with values in H(F̄). Two points have the same class exactly when one is in the G(F)-orbit of the other. A class lies in the kernel exactly when its cocycle is bσ(b)⁻¹ with b ∈ G(F̄), and then o·b is a rational point with this class.

## Main statements

| Declaration | Statement |
|---|---|
| `hom_rob_stab_adelic` | G_z(F) = G_z(𝔸) ∩ G(F) |
| `homRobOrbitEquiv`, `hom_rob_orbit_equiv` | The bijection G_z(F)\G(F) ≃ z·G(F), and its equivariance |
| `hom_rob_reps_iff` | `HomRationalOrbits` for a family of points ⇔ the family represents each orbit once |
| `hom_rob_rational_orbits` | **`HomRationalOrbits` for any right action** |
| `hom_rob_sum`, `hom_rob_sum_complex` | Σ over U(F) = Σ over U(F)/G(F) of Σ over G_z(F)\G(F) |
| `hom_rob_sum_group`, `hom_rob_not_summable` | Finite and infinite stabilizers |
| `hom_rob_countable_iff`, `hom_rob_points_countable` | For countable G(F), U(F) is countable ⇔ U(F)/G(F) is. Sets of points with coordinates in a number field are countable |
| `HomRobDescent` | G(F̄) as a discrete Galois module, U(F) and G(F) as the fixed points, compatible actions, transitivity over F̄ |
| `hom_rob_class_eq`, `hom_rob_class_range`, `hom_rob_class_bij` | **U(F)/G(F) ≃ ker(H¹(F, H) → H¹(F, G))** |
| `HomRobH1` | H¹ for continuous cocycles with values in a discrete group, as a pointed set |
| `hom_rob_galois_orbits`, `hom_rob_embedded_orbits` | **`HomRationalOrbits` indexed by that kernel**, for G(F) ≤ G(𝔸) and for an injective map G(F) → G(𝔸) |
| `hom_rob_adelic_fiber` | The rational orbits in o·G(𝔸) correspond to ker¹(F, H), conditional on the two local inputs below |
| `hom_rob_forms_example`, `hom_rob_forms_infinite` | First example |
| `hom_rob_squares_example`, `hom_rob_squares_orbits` | Second example |

## Hypotheses that remain

| Hypothesis | Where | Meaning | Status and source |
|---|---|---|---|
| Right action of Γ on P | `hom_rob_rational_orbits` and all others | G(F) acts on U(F) | to be instantiated, elementary |
| `hι`, `he` | `hom_rob_stab_adelic`, `homRobAdelic` | U(F) → U(𝔸) is injective and G(F)-equivariant | to be instantiated, elementary |
| `hj` | `hom_rob_embedded_orbits` | G(F) → G(𝔸) is injective | to be instantiated, elementary |
| `o : P` | cohomology, `hom_rob_adelic_fiber` | A rational base point, so U(F) ≠ ∅ | to be instantiated. In the manuscript it is the class of the identity in U = H\G |
| `Countable Γ` | `hom_rob_countable_iff` | G(F) is countable | `hom_rob_points_countable` gives it from affine coordinates |
| `D : HomRobDescent` | cohomology | Galois descent for points (G(F) → G(F̄) itself is not required to be injective), G(F̄) discrete as a Galois module, and G(F̄) transitive on U(F̄) | to be instantiated. Transitivity is the definition U = H\G over F̄. Descent of points is standard |
| `hq` | `hom_rob_adelic_fiber` | `locH`, `locG` and `q` are arbitrary maps in the theorem. They are to be taken as the localization maps, and then `hq` says that localization commutes with H¹(H) → H¹(G) | the local H¹ and the maps are to be constructed, then functoriality |
| `hasse` | `hom_rob_adelic_fiber` | The Hasse principle for G: a locally trivial class in H¹(F, G) is trivial | **external**. The manuscript uses it for simply connected G and cites Chernousov for the exceptional case (TeX 4102–4103) |
| `hloc` | `hom_rob_adelic_fiber` | x ∈ o·G(𝔸) exactly when the class of x is trivial at every place | **external**. At one place it is `hom_rob_class_eq` over F_v. At almost all places one needs integral transporters, from Lang's theorem and smooth lifting (TeX 3998–4001 and 4101–4102) |

`hom_rob_rational_orbits` uses none of the rows after the first.

**Citations.** U(F)/G(F) ≃ ker(H¹(F, H) → H¹(F, G)) is Corollary 1 of Proposition 36 in Serre, *Galois Cohomology*, I.5.4. The manuscript does not cite this book. The statement is proved here, so the citation is for comparison only. The manuscript does not state this description of U(F)/G(F). It uses only the local version, ker¹(F, G_z). For the question which adelic points lie on some Ω_z it uses the Brauer group and Colliot-Thélène and Xu, Theorems 3.2 and 3.3 (TeX 4088–4108). That part of Lemma 13.3, the mass formula (13.7) and the identity (13.6) are not treated here.

## Several rational orbits in one adelic orbit

Two different z, z' ∈ U(F)/G(F) may have Ω_z = Ω_z'. The index set of the sum is U(F)/G(F), and not the set of adelic orbits. The number of rational orbits in Ω_z is m_Ω = #ker¹(F, G_z), and Lemma 13.3 depends on this multiplicity. `homRobAdelic` is the map from rational to adelic orbits. Nothing here says that it is injective.

## Examples

**Binary forms.** G(F) = SL₂(ℚ) acts on the symmetric rational 2 × 2 matrices of determinant one by M·g = gᵀMg. The ambient group is SL₂(ℝ). This is the binary case of the example at TeX 3889. All hypotheses are proved.

- For primes p ≡ 3 mod 4 the forms px² + p⁻¹y² are in different rational orbits, since pq is not a sum of two rational squares. So there are infinitely many orbits. The proof uses Dirichlet's theorem and the theorem on sums of two squares, both from Mathlib.
- All these forms are in the real orbit of x² + y².
- The stabilizer of x² + y² contains the rational rotations, so it is infinite. The stabilizer of the chosen representative is conjugate, hence infinite. A sum over the group diverges there.

The ambient group is real and not adelic. No two of these forms with p ≠ q are in one adelic orbit, since pq is not a sum of two squares in ℚ_p. So the example shows that a map from rational orbits to orbits of a larger group can have infinite fibers. It is not an example with nontrivial ker¹. The stabilizer is a torus, so this is not case (H), but the orbit formalism of §13 applies to it. Its group is noncommutative, so it tests the order of the factors.

**Squares.** ℚˣ acts on ℚˣ by x·g = xg². The data `HomRobDescent` are constructed with S the automorphism group of an algebraic closure of ℚ with its Krull topology, and all fields are proved. The orbits correspond to ker(H¹(ℚ, μ₂) → H¹(ℚ, 𝔾ₘ)). The class of −1 is not trivial, and every stabilizer is {±1}. This shows that the Galois data can hold with several orbits. The group 𝔾ₘ is not simply connected, so it is not a case of the manuscript.

## Limits

1. `hom_rob_rational_orbits` is the orbit decomposition of a set with a group action. It does not count the orbits or describe them.
2. H¹ is a pointed set here. No group structure and no exactness at other places is proved.
3. `hom_rob_adelic_fiber` is a conditional reduction. The local cohomology sets, the restriction maps and the decomposition groups are not constructed, and no instance of `hasse` and `hloc` is given in the file.
4. The other hypotheses of `hom_smoothed_identity` are not touched: heights, sections, fundamental domains and (13.5).

## Status

- Proved in Lean: the orbit and stabilizer statements, the instance of `HomRationalOrbits`, the sums, countability, the kernel description from `HomRobDescent`, and both examples.
- Conditional reduction: `hom_rob_adelic_fiber`.
- Open application: U(F), G(F), G(𝔸) and the Galois action for a number field F.

## Proposed integration (not made)

```lean
import Manin.HomRationalOrbitBridge
```

Register rows (id, kind, status, source, lean, requires, description; tab separated). The first replaces the open row proposed in `ClaudeHomSmoothedUnfolding.md` for `hom-rational-orbits`.

```
hom-rational-orbits	lemma	checked	§13	Manin.hom_rob_rational_orbits	hom-rob-reps,hom-rob-points	Every right action of G(F) gives the orbit and coset indexing
hom-rob-points	data	open	§13	-	geometry	Construct U(F), G(F), G(𝔸) and the equivariant inclusion over a number field
hom-rob-descent	data	open	§13	Manin.HomRobDescent	geometry	Galois-fixed points and transitivity over the algebraic closure
hom-rob-stab	lemma	checked	§13	Manin.hom_rob_stab_adelic	hom-rob-points	The rational stabilizer is the rational part of the adelic stabilizer
hom-rob-reps	lemma	checked	§13	Manin.hom_rob_reps_iff	-	The interface holds exactly for one representative in each orbit
hom-rob-sum	lemma	checked	(13.8)	Manin.hom_rob_sum	-	Sum over rational points as a sum over orbits and cosets
hom-rob-group	lemma	checked	(13.8)	Manin.hom_rob_sum_group	-	A sum over the group counts each point by the order of the stabilizer
hom-rob-infinite	lemma	checked	(13.8)	Manin.hom_rob_not_summable	-	No convergence over the group for an infinite stabilizer
hom-rob-countable	lemma	checked	§13	Manin.hom_rob_countable_iff	-	Rational points are countable exactly when the orbits are
hom-rob-range	lemma	checked	§13	Manin.hom_rob_class_range	hom-rob-descent	The classes of rational points are the kernel of the map on first cohomology
hom-rob-galois	reduction	checked	§13	Manin.hom_rob_embedded_orbits	hom-rob-reps,hom-rob-range,hom-rob-descent	The interface indexed by the kernel on first cohomology
hom-rob-hasse	literature	reference	Lemma 13.3	-	-	Hasse principle for simply connected groups over number fields
hom-rob-local	paper	open	Lemma 13.3	-	hom-rob-descent	Adelic orbits of rational points are detected by local classes
hom-rob-adelic	reduction	checked	Lemma 13.3	Manin.hom_rob_adelic_fiber	hom-rob-range,hom-rob-hasse,hom-rob-local	Rational orbits in one adelic orbit as the locally trivial classes
hom-rob-forms	lemma	checked	§13	Manin.hom_rob_forms_example	hom-rob-reps,hom-rob-infinite	Infinitely many orbits and an infinite stabilizer for binary forms
hom-rob-squares	lemma	checked	§13	Manin.hom_rob_squares_orbits	hom-rob-reps	Galois data and the kernel index for the action through squares
```

The rows for the two examples require no open row, since the examples prove all their hypotheses. Rows for the other 28 helper theorems are omitted here. `check.py` requires a row for every public theorem, so they must be added at integration. The row `hom-rob-hasse` still needs an exact theorem number, to be taken from the literature by whoever integrates it.

## Checks

Base: `3128318`, Lean 4.19.0. From `manin/`, with `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 Manin/HomRationalOrbitBridge.lean
```

Exit code 0, no warnings, 89 s elapsed with other jobs on the machine (14 s user time). The same check on a copy followed by `#print axioms` for 68 named declarations, among them every public theorem, also gave exit code 0. No declaration depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

`lake build`, `check.py` and `Audit.lean` were **not** run, since the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the proofs. It wrote down the expected statements from the manuscript before it opened the Lean file. The same lead session directed both.

**Pass with notes.** No error was found in the proofs or the statements. The reviewer confirmed the orientation of the action and of the cosets, the cocycle convention aσ(a)⁻¹, the continuity of the cocycles, and that exactness is proved and not assumed in `HomRobDescent`. It judged `hom_rob_adelic_fiber` a fair conditional reduction. It repeated the Lean check and the axiom report (exit code 0), and applied the theorems in five tests of its own. One test shows that the hypotheses of `hom_rob_adelic_fiber` are consistent, which is not an arithmetic instance. The notes concerned two docstrings, the list of hypotheses, and the proposed register rows. They were corrected afterwards, and the Lean check was repeated on the final text.

Not reviewed: the original texts of the cited literature, and the full build.
