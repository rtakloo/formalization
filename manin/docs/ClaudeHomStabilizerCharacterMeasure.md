# The character lattices of the stabilizers G_z and the measure da of §13

Issue: [rtakloo/formalization#39](https://github.com/rtakloo/formalization/issues/39). Lean file: [HomStabilizerCharacterMeasure.lean](../Manin/HomStabilizerCharacterMeasure.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`.

**Conditional result.** Under the geometric and adelic premises below, the supplied rational characters of G_z on the fibers of the chosen lifts form a ℤ-basis of X*_F(G_z). The logarithm in the Lean orbit data is Log_z in this basis, and the measure dual to X*_F(G_z) is Lebesgue measure on ℝ^s. The comparison identifies the already supplied measure da of (1.5) with these dual measures; it does not construct that arithmetic measure independently.

**This is a reduction.** Its inputs are geometric data that are not constructed for the varieties of the manuscript. They are listed below. None of them is one of the four conclusions.

## The claim

In §13 (TeX 3903–3965) the stabilizer G_z of z = o·a is identified with H by h ↦ aha⁻¹. The manuscript says that the identification of character lattices is canonical and Galois equivariant, that the characters of the lifts at z form a basis of X*_F(G_z), and that da is dual to this lattice. In (13.2) the height coordinates satisfy

a_z(hg) = a_z(g) − Log_z(h), Log_z(h)(χ) = log|χ(h)|.

The measure in (1.5) (TeX 920–928) is defined with the lifts alone. The comparison in §15 uses both as one measure.

## The proof

1. **Transport** (`homTransport`, `hom_transport_canonical`). χ ↦ χ(a · a⁻¹) maps X*(H) to X*(G_z). Another choice a' differs by an element of H, and characters are invariant under inner automorphisms.
2. **Inner twisting** (`hom_transport_galois`). If o and z are fixed by σ, then o·σ(a) = z, so σ(a)a⁻¹ lies in H. Hence transport commutes with σ, although a need not be rational. This gives X*_F(H) = X*_F(G_z) (`homTransportRational`).
3. **Fibers** (`hom_fiber_transport`, `hom_fiber_character_unique`). If H acts on the fiber at o by χ, then G_z acts on the fiber at z by the transport of χ, for every frame.
4. **Basis** (`hom_lift_characters`, `hom_stabilizer_basis`). The restricted lifts are a basis of P_U^Γ, which is X*_F(H) because X*(H) = P_U compatibly with the Galois action. Steps 2 and 3 carry this basis to z.
5. **Sign** (`hom_frames_shift`). The height is the negative logarithm of a norm, and ‖χ(h)e‖ = |χ(h)|‖e‖. This gives (13.2). Comparison with the field `shift` of `HomPeriodModel` shows that its map L_z is Log_z in the basis of the lifts.
6. **Measure** (`hom_dual_family`, `hom_dual_basis`). Two bases differ by an integral matrix of determinant ±1. For a family that generates a sublattice of index n the dual measure has density 1/n in the coordinates of this family.

**Signs and covolumes.** The sign in (13.2) belongs to L_z and the substitution a = a_z(σ_z(y)) − Log_z(h). The measure da is invariant under it. Only |det| enters the change of basis, so the lattice may be transported by any isomorphism, also by one of determinant −1. The density factor is 1 for each G_z, in agreement with i_U = 1 in (1.5). In the coordinates of a family of index n the dual lattice has covolume n and the density is 1/n, as i_U⁻¹ in (1.5).

## Main statements

| Declaration | Statement |
|---|---|
| `HomRightSpace`, `homStab` | The right action of G on U over the algebraic closure, with Galois action and a rational base point, and the stabilizers |
| `HomRegularFunctions`, `homCharacters`, `HomChar` | Regular functions on G, and X*(S) as the characters that extend to regular functions |
| `homRational`, `HomRatChar` | X*_F(S), the characters with χ(σs) = σχ(s) |
| `homTransportRational` | **X*_F(G_u) ≅ X*_F(G_v)** for rational u and v = u·a |
| `HomLineBundle`, `HomFiberCharacter` | A linearized line bundle through its nonzero vectors, and e·h = χ(h)e on a fiber |
| `HomDualMeasure` | Lebesgue measure on Hom(Λ, ℝ) dual to Λ. It exists and is unique |
| `homLog` | Log_z as a map to Hom(X*_F(G_z), ℝ), without a basis |
| `HomAdelicFrames`, `hom_frames_shift` | Height coordinates as logarithms of norms of a frame, and **(13.2)** |
| `hom_stabilizer_basis` | **The characters of the lifts at z are a basis of X*_F(G_z)** |
| `hom_stabilizer_character_measure` | **The bridge**: this basis, L_z = Log_z in its coordinates, ker L_z = G_z(𝔸)¹, and da_z is Lebesgue measure |
| `hom_stabilizer_adelic_measure` | For the same `AdelicData`: index 1, `H.da` is da_z in the coordinates of the lifts, and dt = dw da_z. That `H.da` is Lebesgue measure is part of `HomPicardCoordinates`. The new part is that da_z is the same measure |
| `hom_adelic_index_infinite` | `hom_adelic_index_one` of issue 34 without `Finite Γ` |
| `homUnfoldingOfDual` | `HomUnfoldingData` of §15 with Lebesgue measure for all z, from (13.5) for each z with its own dual measure |

The dependence on z stays explicit: lattice, basis, logarithm and dual measure are indexed by z.

## Hypotheses of `hom_stabilizer_character_measure`

| Hypothesis | Meaning | Status |
|---|---|---|
| `h : HomPicardSequence`, `Subsingleton XG`, `Subsingleton PG` | The exact sequences of Proposition 1.1, X*(G) = 0 and Pic(G) = 0, as in issue 34 | open |
| `ht` | X*(H) has no torsion. `hom_char_torsionFree` proves it for connected H when characters have closed fibers | open for the actual H |
| `hβ` | X*(H) → P_U is Galois equivariant (TeX 860–861) | open. It was not needed for i_U = 1 |
| `hu` | The lifts restrict to a basis of P_U^Γ modulo torsion | the choice made in §1 |
| `hU : HomRightSpace` | U = H\G over the algebraic closure, with Galois action and a rational point o | open |
| `hR : HomRegularFunctions` | Regular functions are closed under products, inversion, translations and Galois conjugation. Regular functions on H and G_z extend to G, since these subgroups are closed in an affine variety | open |
| `B : HomLineBundle` | The lifts restricted to U, with their linearizations (Proposition 1.1, Step 4) | open |
| `hβc` | The lift with the class β(χ) has the character χ at o. This is the description of the middle map in (1.3) (TeX 844–858), with uniqueness of linearizations | open, the essential geometric premise |
| `hz` | The orbit representatives are rational | open, the choice of z |
| `hc` | `c z k` is supplied with type `HomRatChar`, so its algebraicity and definition over F are hypotheses here. `hc` identifies it with the action on the fiber of the k-th lift at z; `hom_fiber_character_exists` concerns the underlying fiber character. | open, a definition and geometric identification |
| `A : HomAdelicFrames` | The height formula of §13, and that G_z(𝔸) acts on the rational frame by the adelic points of the same character | open |
| `D : HomPeriodModel` | The orbit data of §§13–15 | open, `hom-period-model` |
| `ev`, `ab`, `pz` | `ev z` is the evaluation of characters over F on G_z(𝔸), `ab` is the logarithm of the idele norm, and `pz z` is the representative of the orbit `act z` | interpretation, not enforced by the types |

The essential new premises are `hβ`, `hβc` and `A`, in addition to the structural data `hU`, `hR`, `B`, `D`, `hz` and `hc` and to those of issue 34. It is not proved that they are minimal. "L_z = Log_z" refers to the logarithm formed with the supplied `ev` and `ab`, and only `A` connects the adelic data with the stabilizers. Galois descent of the lattices, independence of a, the basis property at z, the sign and the determinant are proved.

`hom_stabilizer_adelic_measure` also uses `HomLatticeMeasure` and `HomPicardCoordinates` of issue 34. It does not use `Finite Γ`. With Γ finite, K would be a finite extension of its fixed field, and could not be the algebraic closure of a number field. In `hom_adelic_index_one` no field K occurs, and there Γ may be the group of a finite splitting extension.

## Examples

1. `hom_measure_lattice_example`. For ℤ² and the family (1, 1), (1, −1) the determinant is −2 and the index is 2. The dual measure of ℤ² is half of Lebesgue measure in the coordinates of the family.
2. `hom_measure_model_example`. G is the semidirect product of ℚˣ with ±1 acting by inversion, and U = ±1. Both points have the stabilizer ℚˣ, but the lift with the character x at 1 has the character x⁻¹ at −1. The logarithm in the lift coordinates changes its sign between the two points, and da does not change. All hypotheses of `hom_stabilizer_character_measure` are verified, so they are consistent.

The second example is a test of the algebra. Both points lie in one G(ℚ)-orbit, and the adelic side is a separate model that is not built from G. The Galois action is trivial, so no nontrivial cocycle σ(a)a⁻¹ is tested. The group is neither connected nor semisimple, the boundary is empty, and the adelic side has one real coordinate. It does not test `hom_stabilizer_adelic_measure` or `homUnfoldingOfDual`.

## Limits

1. No number field instance is constructed. (13.5) and Proposition 15.1 are not proved here.
2. Surjectivity of Log_z (TeX 3942) is not proved. In `homUnfoldingOfDual` it is contained in the section `d`.
3. That the Tamagawa measure of [G_z]¹ is τ(G_z) for this da (TeX 3961) is a statement about Tamagawa measures. It enters through the hypothesis `haar` of `homUnfoldingOfDual`, as (13.5).
4. The space Z of `HomPeriodModel` has to be ℝ^s with the lift coordinates.
5. `HomChar` uses characters of the group of geometric points. Nothing is said about group schemes.

## Proposed integration (not made)

Import line for `Manin.lean`, after the modules of issues 33 and 34:

```lean
import Manin.HomStabilizerCharacterMeasure
```

Register rows (id, kind, status, source, lean, requires, description; tab separated). The first five are open data.

```
hom-right-space	data	open	§13	Manin.HomRightSpace	geometry	Construct U over the algebraic closure with the actions of G and of the Galois group
hom-regular-functions	data	open	Proposition 1.1	Manin.HomRegularFunctions	geometry	Regular functions on G and extension from closed subgroups
hom-class-equivariant	data	open	Proposition 1.1	-	hom-picard-sequence	Galois equivariance of the map from characters to the Picard group of U
hom-lift-bundles	data	open	Proposition 1.1	Manin.HomLineBundle	hom-right-space,hom-picard-sequence	Linearized lifts on U with the fiber character of their class at the base point
hom-adelic-frames	data	open	(13.2)	Manin.HomAdelicFrames	hom-period-model,hom-lift-bundles	Height formula and action of the adelic stabilizer on rational frames
hom-sc-transport	data	checked	§13	Manin.homTransportRational	hom-right-space,hom-regular-functions	Canonical isomorphism of the character lattices over F for inner forms
hom-sc-fiber	lemma	checked	§13	Manin.hom_fiber_transport	hom-sc-transport,hom-lift-bundles	The stabilizer acts on the fiber by the transported character
hom-sc-basis	reduction	checked	§13	Manin.hom_stabilizer_basis	hom-sc-fiber,hom-class-equivariant,hom-ci-torsion	The characters of the lifts are a basis for every stabilizer
hom-sc-shift	lemma	checked	(13.2)	Manin.hom_frames_shift	hom-adelic-frames	The shift of the height coordinates with its sign
hom-sc-density	lemma	checked	(1.5)	Manin.hom_dual_family	-	Density of the dual measure for a family of finite index
hom-sc-dual	lemma	checked	§13	Manin.hom_dual_basis	hom-sc-density	The dual measure is Lebesgue measure in every basis
hom-sc-bridge	reduction	checked	§13	Manin.hom_stabilizer_character_measure	hom-sc-basis,hom-sc-shift,hom-sc-dual	Logarithm and dual measure of every stabilizer in the coordinates of the lifts
hom-sc-index	reduction	checked	(1.5)	Manin.hom_adelic_index_infinite	hom-ci-independent,hom-ci-split,hom-ci-torsion,hom-picard-coordinates,hom-lattice-measure,adelic-data	Index one without finiteness of the Galois group
hom-sc-adelic	reduction	checked	(1.5)	Manin.hom_stabilizer_adelic_measure	hom-sc-basis,hom-sc-dual,hom-sc-index	The measure da of (1.5) is the dual measure of every stabilizer
hom-sc-unfolding	data	checked	(13.5)	Manin.homUnfoldingOfDual	hom-sc-dual,hom-sc-bridge,hom-right-haar-data,hom-period-model	Unfolding data with one measure da, from (13.5) for each stabilizer with its dual measure
hom-sc-test-lattice	lemma	checked	(1.5)	Manin.hom_measure_lattice_example	hom-sc-density	Test with determinant -2
hom-sc-test-model	lemma	checked	§13	Manin.hom_measure_model_example	hom-sc-bridge	Test with inverse characters at two points
```

These rows presuppose the rows proposed for issues 33 and 34. They list the main statements. `check.py` also requires a row for each of the other 33 theorems of the file, and the integrator has to add them. The reports for issues 33 and 34 have the same gap.

The row `hom-character-measure` can then require `hom-sc-bridge`, `hom-sc-adelic`, `hom-sc-unfolding` and the open data. It stays `open`.

## Checks

Base: `3128318`, Lean 4.19.0. From `manin/`, with `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 Manin/HomStabilizerCharacterMeasure.lean
```

Exit code 0, no warnings. The same check on a copy followed by `#print axioms` for all 75 named declarations also gave exit code 0. They depend at most on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

`lake build`, `check.py` and `Audit.lean` were **not** run, since the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the original proofs and wrote down the expected statements from the manuscript before reading the Lean file. The same lead session directed both.

First round: **pass with notes** for the Lean file and the report. The reviewer found no circularity and no wrong sign or factor, repeated the check, and the axiom report for the main theorems, and fed the output of the bridge for all z into `homUnfoldingOfDual`. The main note was that `Finite Γ` in `hom_stabilizer_adelic_measure` excludes the algebraic closure. The hypothesis was removed with `hom_adelic_index_infinite`, whose proof is **the reviewer's**, so for this one lemma the reviewer is not independent; the lead session read it. The other notes corrected the account of the second example, of the premises, and of the density factor.

Second round, on the Lean file with shasum `0dc8d04b1e3aabb83372f2439a89a0dabdd5154b`: **pass** for the Lean file, **pass with notes** for the report. The reviewer compared it with the first version, confirmed that `Finite Γ` is gone and that no other statement changed, and repeated the check. The notes concerned the register rows and the wording of this section. They were applied as proposed and not reviewed again.

Not reviewed: the proofs in the supporting files, whose compiled `.olean` files were used without rebuilding, the cited literature, (13.5), the mass τ(G_z), surjectivity of Log_z, and a model with a nontrivial cocycle. TeX lines were compared with a local copy of the source, not with the published PDF.
