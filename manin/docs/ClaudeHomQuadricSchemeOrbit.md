# The open orbit of ℙ¹ × ℙ¹ as the scheme T\SL₂

Issue: [rtakloo/formalization#81](https://github.com/rtakloo/formalization/issues/81). Lean file: [HomQuadricSchemeOrbit.lean](../Manin/HomQuadricSchemeOrbit.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), the notation U = H\G, o = H·1, z·g of the section "Rational orbits and adelic periods" (TeX 3754–3757, 3778). Base: bootstrap `767b000`. It continues [the product scheme, #69](IpadHomQuadricProductSchemeIso.md) and [the orbits, #60](ClaudeHomQuadricBrauerOrbit.md).

k is a field. X = ℙ¹ × ℙ¹ over k is `homQpsX k` of #69. T is the split diagonal torus t ↦ diag(t, t⁻¹).

**Result.** Let U be the open complement in X of the range of the relative diagonal. Then U is isomorphic over k to the affine scheme of 2 × 2 matrices of trace one and determinant zero. The map SL₂ → U, g ↦ z₀·g = g⁻¹z₀g, is a T-torsor that is trivial on each of four explicit opens. It is the quotient of SL₂ by T in the category of schemes. The points of U over a field, over its completions and over the adele ring are the modeled points of #60, with the same action. No statement has a hypothesis beyond its data.

| Status | Content |
|---|---|
| Proved, every field k | `homQsoIso`, `hom_qso_iso_over`: U ≅ Spec A over k |
| Proved, every field k | `hom_qso_iso_point`: the isomorphism in the coordinates of #69 on all four charts |
| Proved, every commutative base ring | `hom_qso_torsor`, `hom_qso_quotient`, `hom_qso_triv`: torsor, quotient and local triviality for SL₂ → Spec A |
| Proved, every field k | `hom_qso_u_torsor`, `hom_qso_u_quotient`, `homQsoUCoequalizer`, `hom_qso_u_triv`: the same for SL₂ → U |
| Proved, every commutative base ring | `hom_qso_stabilizer_scheme`: the fiber of π over z₀ is T, as a scheme |
| Proved, every field k | `homQsoUPts`, `hom_qso_upts_map`, `hom_qso_upts_proj`, `hom_qso_upts_act`: U(R) for every k-algebra R in the universe of k, naturality, π and the action |
| Proved, all fields | `homQsoFieldPts`, `hom_qso_field_pts`: U(K) is `HomOhcQuadric K`, for K in the universe of k |
| Proved, every number field | `hom_qso_integral_place`: integral points at every finite place |
| Proved, every number field | `homQsoAdelicPts`, `hom_qso_adelic_component`, `hom_qso_adele_act`, `hom_qso_adele_diag`: U(𝔸_F) is `HomOhcAdelicQuadric` |
| Proved, every number field | `hom_qso_adelic_borel`, `hom_qso_local_borel`: the Borel σ-algebras agree |
| Open | Nothing in the scope of #81. See the limits below |

## Definitions

- `homQsoU k`: the open subscheme of `homQpsX k` whose set is the complement of the range of `pullback.diagonal (homQpcStruct k)`. In the chart i it is the set where the local determinant of #64 and #69 is invertible (`hom_qso_diag_chart`). `homQsoUStr k` is its structure map, from that of X.
- A = `HomQsoA k` = k[x, y, z, w]/(x + w − 1, xw − yz), with the universal matrix M = (x, y; z, w). `homQsoV k` = Spec A.
- B = `HomQsoB k` = k[a, b, c, d]/(ad − bc − 1). `homQsoSL k` = Spec B.
- T = `homQsoTor k` = Spec k[t, t⁻¹]. `homQsoProd k` = T ×_k SL₂ is the pullback of Mathlib.
- `homQsoAct k` : T × SL₂ → SL₂. On R-points it is (t, g) ↦ diag(t, t⁻¹)g (`hom_qso_act_point`).
- `homQsoPi k` : SL₂ → Spec A, and `homQsoProj k` = π followed by `homQsoIso k`.
- `HomQsoPt R`: the matrices over a commutative ring R with trace one and determinant zero.

The ring maps are determined by the constants and the matrix (`hom_qso_a_ext`, `hom_qso_b_ext`), so the proofs on rings are computations with matrices over an arbitrary commutative ring.

## Orientation

z₀ = diag(1, 0) and M·g = g⁻¹Mg. If g has rows (a₀, a₁) and (b₀, b₁), then

z₀·g = (b₁a₀, b₁a₁; −b₀a₀, −b₀a₁) (`hom_qso_orb_val`).

g maps to the pair P = [a₀ : a₁], Q = [b₀ : b₁]. The first factor is the first row. On the chart (c, d) of #69 the coordinates are a_{1−c}/a_c and b_{1−d}/b_d (`hom_qso_proj_point`). T acts on the left, and SL₂ acts on the right of U by (P, Q)·h = (Ph, Qh) (`hom_qso_n_act`).

Put N(c, d) = P_c Q_d/Δ with Δ = P₀Q₁ − P₁Q₀. This is a regular function on U, equal up to sign to an entry of M:

| (c, d) | N(c, d) | P_{1−c}/P_c | Q_{1−d}/Q_d |
|---|---|---|---|
| (0, 0) | −M₁₀ | M₁₁/M₁₀ | −M₀₀/M₁₀ |
| (0, 1) | M₀₀ | M₀₁/M₀₀ | −M₁₀/M₀₀ |
| (1, 0) | −M₁₁ | M₁₀/M₁₁ | −M₀₁/M₁₁ |
| (1, 1) | M₀₁ | M₀₀/M₀₁ | −M₁₁/M₀₁ |

Here the rows and columns of M are numbered 0, 1. The last two columns are N(1−c, d)/N(c, d) and N(c, 1−d)/N(c, d).

## The isomorphism

1. On the open set N(c, d) ≠ 0 of Spec A the last two columns define a map to the chart (c, d). It identifies this open set with the locus in the chart where the local determinant is invertible (`hom_qso_kappa_loc`). The inverse ring map is constructed explicitly.
2. N(0, 1) − N(1, 0) = 1, so the four opens cover Spec A. Their images cover U by #69.
3. Two points of two charts agree in X exactly when each coordinate is equal, or inverse if the chart of that factor changes (`hom_qso_xpt_eq`). This uses the intersections of #69. Such points have the same matrix, and conversely (`hom_qso_meet`).
4. So the two covers have the same intersections, and the schemes are isomorphic (`hom_qso_two_covers`).

## The quotient

- **Kernel pair.** Over any commutative ring z₀·g = z₀·h holds if and only if g = diag(t, t⁻¹)h for exactly one unit t (`hom_qso_fiber`). This gives SL₂ ×_U SL₂ ≅ T × SL₂, by (t, g) ↦ (tg, g).
- **Sections.** Where N(c, d) is invertible the matrix with rows (N(0, d), N(1, d)) and (N(c, 0), N(c, 1))/N(c, d) is in SL₂ and maps to M.
- **Descent.** `hom_qso_descend`: a map of schemes with sections over the members of an open cover is the coequalizer of its kernel pair. This is the descent statement that the issue asked for. It is proved here, by gluing, and no quotient-scheme API is used.

The universal property is:

`hom_qso_u_quotient k h e : ∃! q : U ⟶ Z, homQsoProj k ≫ q = h`, for every scheme Z and h : SL₂ ⟶ Z with `e : homQsoAct k ≫ h = pullback.snd _ _ ≫ h`.

Z is an arbitrary scheme in the universe of k, not necessarily over k.

## Points

- `homQsoUPts φ`: for φ : k → R the morphisms Spec R → U over φ are the elements of `HomQsoPt R`. R is any commutative ring in the universe of k.
- For a field K, `HomQsoPt K` is `HomOhcQuadric K` by definition. The action, z₀, the torus and the base change of points also agree by definition (`hom_qso_model_field`). The content is the identification with the morphisms to the actual U.
- `hom_qso_local_transitive`: over every local ring R, each element of `HomQsoPt R` is z₀·g with g ∈ SL₂(R).
- **Integral points.** 𝒪_w is not an F-algebra, so Spec 𝒪_w has no morphism to U over F. Integral points need a model. It is Spec A over 𝓞_F, and U is its base change to F (`hom_qso_to_model_square`). A point of U(F_w) extends to an 𝒪_w-point of this model if and only if its matrix is integral in the sense of #60. `hom_qso_integral` is the same for any subring.

## Adeles

𝔸_F is `AdeleRing (𝓞 F) F` of Mathlib, the product of the infinite completions and the restricted product over the finite places.

- `HomOhcAdelicQuadric` is by definition the set of families of matrices over the F_v that are integral at almost all places. That the components of an 𝔸_F-point form such a family, and that each such family comes from one 𝔸_F-point, is proved. It uses that a matrix has finitely many entries and that there are finitely many infinite places.
- `homQsoAdelicPts F` is the bijection of the morphisms Spec 𝔸_F → U over F with this set. The component at v is the restriction to Spec F_v (`hom_qso_adelic_component`).
- `homQsoAdeleGroup F`: SL₂(𝔸_F) is isomorphic to `homOhcAdelicGroup`. The bijection `homQsoAdelePts F` of the matrices over 𝔸_F with `HomOhcAdelicQuadric` is equivariant for the right actions (`hom_qso_adele_act`) and sends a rational point to its diagonal image (`hom_qso_adele_diag`). With `hom_qso_upts_act` and `hom_qso_upts_map` this gives the statement for the morphisms to U.
- **Borel structure.** U(𝔸_F), as the set of matrices `HomQsoPt (𝔸_F)`, has the topology of the entries in 𝔸_F (`homQsoTop`). Its Borel σ-algebra is the σ-algebra `homRmjAdelicMeasurable` that #51 uses, which is generated by the local components. This is not clear from the definition, since the restricted product topology is not the topology induced by the product of the F_v. The proof covers the restricted product by countably many open subsets on which the two topologies agree (`hom_qso_restricted_borel`), and shows that 𝔸_F is second countable.

## Premises

None. `hom_qso_adele_borel`, `hom_qso_local_borel` and `hom_qso_adelic_borel` take a measurable structure on each F_v with `BorelSpace`, as in #51.

## Limits

1. Only G = SL₂ with the split diagonal torus is treated. Proposition 13.1 is not proved here.
2. Haar measures, masses, Brauer groups, heights and metrics are not compared.
3. X is the product in #69. That X is a smooth equivariant compactification of U, and that SL₂ acts on X as a scheme, is not stated. The action is constructed on U.
4. The group scheme axioms of T and SL₂ are not stated as such. The actions are identified on R-points for every R.
5. The topology on U(𝔸_F) is the one induced from the matrix entries in 𝔸_F⁴. That the image is closed, and independence of the embedding, are not stated.
6. 𝔸_F is compared for number fields only. For general `HomOhcPlaces` no adele ring is defined here.
7. Transitivity of SL₂(𝔸_F) on U(𝔸_F) is not restated here. On the modeled side it is `hom_qbo_adelic_transitive` of #60. No quotient topology is compared.

## Proposed register and import lines

For the bootstrap integrator; no shared file was changed.

- `import Manin.HomQuadricSchemeOrbit` in `Manin.lean`.
- `homQsoIso`, `hom_qso_iso_over`, `hom_qso_iso_point`: checked. Prerequisites: #64, #68, #69.
- `hom_qso_u_torsor`, `hom_qso_u_quotient`, `hom_qso_u_triv`, `hom_qso_proj_point`: checked. They identify the scheme orbit for the split-quadric instance.
- `hom_qso_field_pts`, `hom_qso_integral_place`, `homQsoAdelicPts`, `hom_qso_adelic_component`, `hom_qso_adele_act`, `hom_qso_adele_diag`: checked. Prerequisite: #60.
- `hom_qso_adelic_borel`: checked. Prerequisite: `homRmjAdelicMeasurable` in `HomRestrictedMetricJacobian`.

## Checks

- Lean 4.19.0, run from `manin/`: `lake env lean -j1 Manin/HomQuadricSchemeOrbit.lean`, with `-o` to write the compiled module to a scratch folder. Exit code 0, no errors or warnings.
- `#print axioms` on all 220 named declarations of the file: only `propext`, `Classical.choice` and `Quot.sound`.
- A search of the file for `sorry`, `admit`, `axiom`, `native_decide` and `set_option` finds nothing.
- A full `lake build` and `check.py` were not run.
- The file was checked at bootstrap `767b000`. It imports `Manin.HomQuadricProductSchemeIso` (#69), which is in the bootstrap branch and not in the Claude branch, so it does not compile on the Claude branch alone.
- Review: a separate agent, which did not write the proofs, fixed its expected statements from the TeX, #60 and #69 first. It compared types and definitions, repeated the Lean check and the axiom list, and followed two explicit matrices over ℚ through the projection. Verdict: pass with corrections, all in wording. They are included, and the Lean check was repeated after them.
