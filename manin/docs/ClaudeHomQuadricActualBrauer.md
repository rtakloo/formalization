# The Brauer quotient of T\SL₂ and its evaluation

Issue: [rtakloo/formalization#83](https://github.com/rtakloo/formalization/issues/83). Lean file: [HomQuadricActualBrauer.lean](../Manin/HomQuadricActualBrauer.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), Lemma 13.3 and (13.6) (`lemm:orbits`, `eqn:orbits`, TeX 4081–4148), for the split example only. It continues [#60](ClaudeHomQuadricBrauerOrbit.md).

U is the quadric of 2 × 2 matrices of trace one and determinant zero. F[U] = F[x, y, z, w]/(x + w − 1, xw − yz). F is a field, and a number field in the last theorem.

**Result.** In #60 the group `Br` and the evaluation `ev` were arbitrary. Here `Br` is the group of Azumaya algebras over F[U] modulo Brauer equivalence, divided by the image of Br(F). `ev` is base change to F_v along the points of U(𝔸). For these, the comparison of #60 follows from one statement about Azumaya algebras over a polynomial ring:

Br(F) → Br(F[s, q]) is surjective.

This statement is not proved here. It is a hypothesis, and it follows from two instances and one consequence of classical theorems, all three named. The full Brauer group is treated, not only its algebraic part. Neither Br(Ū) = 0 nor Pic(Ū) = ℤ is assumed.

This is a reduction. It is not a proof of Lemma 13.3, not even for the split example: the three Brauer inputs are open, and τ(T) = 1 is a hypothesis here. [#82](ClaudeHomQuadricTamagawaMass.md) proves τ(T) = 1 for the actual mass, but the two results are not combined in Lean.

| Status | Content |
|---|---|
| Proved, every commutative ring R | `homQabGroup`, `homQabMap`, `hom_qab_map_id`, `hom_qab_map_comp`: Br(R) is an abelian group under ⊗, and a functor of R |
| Proved, every commutative ring R | `hom_qab_split`: an Azumaya algebra with trivial class is End(P), P a progenerator |
| Proved, noetherian R, when the overlap ring R[1/fg] is a domain with primitive vectors (`HomQabPrimitive`; for example a factorial domain or a localization of one) | `hom_qab_patch`: an Azumaya algebra that splits over two principal open sets that cover Spec R splits |
| Proved, every field F | `hom_qab_injective`: Br(U) → Br(F[s, q]) × Br(F[s, q]), for the two planes that cover U, is injective |
| Proved, every field F | `hom_qab_point_bijective`, `hom_qab_section`: points of U are homomorphisms from F[U], and each point of U(F) splits Br(F) → Br(U) |
| Proved, every field F | `hom_qab_comparison_iff`: for the actual group and evaluation, `HomQboComparison` holds if and only if Br(F) → Br(U) is surjective |
| Proved, from #81 | `homQabScheme`, `hom_qab_scheme_point`: Spec F[U] is the open orbit in ℙ¹ × ℙ¹, and the points agree |
| Proved from Br(F[s, q]) = Br(F) | `hom_qab_constant`, `hom_qab_comparison`: every class of Br(U) is constant, and `HomQboComparison` |
| Proved from Br(F[s, q]) = Br(F) and τ(T) = 1 | `hom_qab_orbit_identity`: (13.6) |
| Proved from the three inputs below | `hom_qab_plane_constant`: Br(F[s, q]) = Br(F) |
| Open | The three inputs. τ(T) = 1 is a hypothesis here; see #82 |

## Definitions

- `HomQabPro R P`: P is finite, projective and faithful.
- `HomQabEqv R X Y`: X ⊗ End(P) ≅ Y ⊗ End(Q) for progenerators P, Q. Matrix algebras alone would not suffice, because F[U] has projective modules that are not free.
- `HomQabBr R`: Azumaya algebras over R (`IsAzumaya` of Mathlib) modulo `HomQabEqv`. The sum is ⊗, zero is R, and −[X] is the class of the opposite algebra.
- `homQabMap f`: the map X ↦ S ⊗ X for f : R → S.
- `HomQabQuotient F` = Br(F[U]) / image of Br(F).
- `homQabLocal Pl y v b` = b(y_v) − b(z₀) in Br(F_v), for y ∈ U(𝔸). It is a homomorphism on the quotient.
- `homQabEval Pl χ b y` = ∏_v χ_v(b(y_v) − b(z₀)).

Mathlib 4.19 has `IsAzumaya`, the two instances R and Mₙ(R), and for a field the set `BrauerGroup` without a group structure. It has no Brauer group of a ring or a scheme. No comparison with `BrauerGroup` of Mathlib is proved.

**The characters χ_v.** In the manuscript χ_v = exp(2πi·inv_v). The local invariants are not in Mathlib. The theorems hold for every family of characters χ_v of Br(F_v), so in particular for that one.

**Normalization.** The evaluation is normalized at z₀ = diag(1, 0). So constant classes evaluate to one without the reciprocity law. `hom_qab_eval_raw` shows that the value is ∏_v χ_v(b(y_v)) when the supports are finite and the product of the χ_v over the class b(z₀) ∈ Br(F) is one. For the local invariants this last condition is the theorem of Hasse, Brauer and Noether. It is a hypothesis of that lemma only.

**Finite support.** `homQabEval` uses `finprod`, which is 1 when infinitely many factors differ from 1. Finite support of v ↦ b(y_v) − b(z₀) for a general class b is not proved here. Classically it holds, because b extends to an integral model and Br(𝒪_v) = 0. Under the premise the only class is 0 and every factor is 1, so the final theorems do not depend on this convention.

In `hom_qab_comparison_iff` the evaluation carries no information. If the quotient is trivial, every evaluation is 1. If it is not, the comparison already fails on the group. So the equivalence holds for every χ.

**Orientation.** z₀ and the coordinates are those of #60, with the right action M·g = g⁻¹Mg. `hom_qab_orbit_identity` uses the terms of #60 without change.

## The argument

1. The matrices with column space different from the line (0; 1) are (1 − sq, q; s(1 − sq), sq). They form a plane with coordinates s, q. Exchanging the two indices gives a second plane. The two cover U.
2. Let b vanish on both planes. The set x ≠ 0 lies in the first and w ≠ 0 in the second, and x + w = 1. So b = [X], with X = End(P₁) over F[U][1/x] and X = End(P₂) over F[U][1/w].
3. The ring B = F[U][1/xw] is a localization of F[s, q]. So it is a domain in which vectors have primitive parts. It follows that the two splittings over B differ by an isomorphism P₁ ≅ P₂ over X (`hom_qab_noether`). This step replaces Pic(B) = 0.
4. The pairs that agree over B form a progenerator P over F[U], and X = End(P). So b = 0.
5. If every class on the plane is constant, a class of Br(U) with b(z₀) = 0 vanishes on the first plane. The point (1, 0; 1, 0) is on both planes, so b vanishes on the second.

Steps 1 to 4 use no premise. Step 5 uses Br(F[s, q]) = Br(F).

## The remaining input

`hom_qab_number_field` has these hypotheses. All are about the group `HomQabBr`.

1. `HomQabLine F`: Br(F) → Br(F[t]) is surjective.
2. `HomQabLine F(s)`: the same for the field F(s).
3. `HomQabGeneric F`: Br(F[s][q]) → Br(F(s)[q]) is injective.
4. τ(T) = 1, as in #60. It is a separate hypothesis and is not touched here.

Items 1 and 2 are for fields of characteristic zero. They are false for a field that is not perfect. So they are not stated for all fields.

Source: M. Auslander and O. Goldman, *The Brauer group of a commutative ring*, Trans. Amer. Math. Soc. 97 (1960), 367–409. Theorem 7.5 concerns Br(k[t]) and perfect fields. Theorem 7.2 says that Br(R) → Br(K) is injective for a regular domain R with fraction field K, and item 3 follows from it with R = F[s][q]. **This paper was not read.** The AMS page asked for a browser check. The numbers are taken from S. Gille and N. Semenov, [arXiv:1303.5344](https://arxiv.org/abs/1303.5344), which was read in part: Theorem 7.2 is quoted in the proof of Lemma 4.4, and Theorem 7.5 in the proof of Proposition 4.2. Proposition 4.2 there gives the failure over fields that are not perfect. Its Lemma 4.4 gives the prime-to-p part of Br(R) = Br(R[T]) in characteristic p, and its proof cites Grothendieck for the line over a field. The positive statement for characteristic zero, which is the one needed, was not found in the part read. The exact wording of Theorem 7.5 has to be checked at the source. In characteristic p, Br(F[s, q]) = Br(F) fails for every F (Gille–Semenov, Proposition 4.2, d ≥ 2), so there `hom_qab_constant` and `hom_qab_comparison` are vacuous.

**The exact missing construction.** For items 1 and 2: that Br(k̄[t]) = 0 (Tsen's theorem and maximal orders over k̄[t]), and descent from k̄ to k. For item 3: reflexive modules over the regular ring F[s][q] of dimension two are projective. None of this is in the pinned Mathlib.

## Comparison with Colliot-Thélène–Xu

The version read is [arXiv:0712.1957v1](https://arxiv.org/abs/0712.1957v1), Sections 2 and 3, only in the parts used. The published version, Compositio Math. 145 (2009), was not compared.

Proposition 2.10(ii): for G semisimple simply connected and H ⊂ G connected, Pic H ≅ Br_*X ≅ Br X/Br k for X = G/H. Here Br_*X is the group of classes that vanish at the base point. Diagram (3.1) relates the evaluation on X(𝔸) to the local pairings H¹(k_v, H) × Pic H → Br k_v.

| Hypothesis | For this example |
|---|---|
| Characteristic zero (assumed in the whole Section 2) | Holds for a number field. The Lean theorems up to `hom_qab_comparison` do not assume it. It is needed for the truth of items 1 and 2 |
| G semisimple, simply connected | G = SL₂. A known fact, not stated in Lean |
| H connected | H = T ≅ 𝔾_m. Not stated in Lean |
| G → G/H is the torsor | Proved in #81 (`hom_qso_u_torsor`) |
| Compatibility of the evaluations | Here both sides are one: Pic(T) = 0 on the side of T (#60), and a trivial quotient on the side of U. So diagram (3.1) is not used |

The theorem of Colliot-Thélène and Xu is not used as a premise. The result agrees with it: Br X/Br k ≅ Pic T = 0.

**Algebraic and full Brauer group.** `HomQabBr` is the full group of classes of Azumaya algebras. Br₁, the kernel of the map to Br(Ū), is not defined in Lean. It is a subgroup, so its quotient by Br(F) is also trivial under the same input. The route by H¹(F, Pic Ū) was not followed. `hom_qbo_character_zero` of #60 is not used.

**Cohomological Brauer group.** H²_ét(U, 𝔾_m) does not occur. For a smooth affine U it agrees with the Azumaya group by a theorem of Hoobler, as quoted in Gille–Semenov, Section 1.2. That is not in Lean.

## Bridge to the scheme U

F[U] has the same presentation as `HomQsoA` of [#81](ClaudeHomQuadricSchemeOrbit.md), up to unfolding of definitions. So the results of #81 apply:

- `homQabScheme`: Spec F[U] is isomorphic over F (`hom_qab_scheme_over`) to the complement of the diagonal in ℙ¹ × ℙ¹.
- `hom_qab_scheme_point`: the homomorphisms F[U] → F_v used in the evaluation are the points of this scheme in `homQsoFieldPts`.

Br(U) means the Brauer group of the ring F[U]. Azumaya algebras over schemes are not in Mathlib. That they agree with Azumaya algebras over F[U] for the affine scheme U is not stated in Lean.

## Limits

1. Only T\SL₂ with T split diagonal. Both sides of the comparison are zero, so no nontrivial class is tested.
2. F and all F_v lie in one universe, and Azumaya algebras are taken in the universe of the ring.
3. `HomQboComparison` gives an isomorphism of groups and equal evaluations. It is not shown that the isomorphism is the map δ_tors of the torsor. Between two zero groups there is only one map.
4. Lemma 13.3 for other U, the Tamagawa number and the local invariants are not treated.

## Proposed register and import lines

For the bootstrap integrator; no shared file was changed.

- `import Manin.HomQuadricActualBrauer` in `Manin.lean`. It imports `Manin.HomQuadricBrauerOrbit` (#60) and `Manin.HomQuadricSchemeOrbit` (#81).
- `homQabScheme`, `hom_qab_scheme_point`: checked. Prerequisite: #81.
- `hom_qab_patch`, `hom_qab_injective`, `hom_qab_comparison_iff`: checked, no premise.
- `hom_qab_constant`, `hom_qab_comparison`: checked reductions, with the premise Br(F[s, q]) = Br(F).
- `hom_qab_plane_constant`: checked reduction to `HomQabLine F`, `HomQabLine F(s)` and `HomQabGeneric F`.
- `hom_qab_number_field`: checked reduction, with these three and τ(T) = 1.
- `HomQabLine`, `HomQabGeneric`: open, literature (Auslander–Goldman, Theorems 7.5 and 7.2, statement to be checked at the source).
- For this U they replace the premise `HomQboComparison` of #60. The general row `hom-orbit-identification` stays open.

## Checks

- Lean 4.19.0, run from `manin/`: `lean -j1 Manin/HomQuadricActualBrauer.lean`, with `-o` to write the compiled module, against the compiled modules of #60 and #81. Exit code 0, no errors or warnings.
- `#print axioms` on the 125 named declarations: only `propext`, `Classical.choice` and `Quot.sound`. The three unnamed instances (sum, zero and inverse on `HomQabBr`) are used in `homQabGroup`, which is in the list.
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in the file.
- A full `lake build` and `check.py` were not run.
- The file was checked at bootstrap `767b000` with the module of #81. It does not compile on the Claude branch alone, because #81 imports `Manin.HomQuadricProductSchemeIso`, which is in the bootstrap branch only.
- Review: a separate agent, which did not write the proofs, fixed its expected statements from the TeX, #60 and the standard definitions first. It compared types and definitions, repeated the Lean check and the axiom list, and applied the theorems at F = ℚ. Verdict: pass with corrections, all in wording. They are included, and the Lean check was repeated after them. The reviewer also could not read Auslander–Goldman.
