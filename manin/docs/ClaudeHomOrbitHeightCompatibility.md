# Heights of rational points as transported orbit coordinates

Issue: [rtakloo/formalization#42](https://github.com/rtakloo/formalization/issues/42). Lean file: [HomOrbitHeightCompatibility.lean](../Manin/HomOrbitHeightCompatibility.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. Base: `3128318`.

**Result.** `HomHeightMatch`, the height compatibility used in the unfolded identity (15.1), is proved from local data: linearized line bundles with local metrics, and invariant sections of the boundary bundles. The product formula over a number field is the theorem of Mathlib.

The explicit quadric example is a matrix, metric and coordinate model. Its coordinate equivalence `b` is supplied; Lean does not identify its bundles with the Picard basis of ℙ¹ × ℙ¹. That geometric identification in the discussion below is informal, and the example does not instantiate the manuscript's compactifications.

| Status | What |
|---|---|
| Proved in Lean | The product formula for the completions of a number field, in the form used here. The height match for T\SL₂ over every number field, with no geometric hypothesis. |
| Conditional reduction | `hom_ohc_height_match`: the height match for any G and U with the data `HomOhcBundle`, `HomOhcSection`, `HomOhcAdelic`. |
| Open application | These data for the compactifications of the manuscript: Proposition 1.1 and metrics from integral models. |

## The claim

Let z ∈ U(F), and let L_i, i ∈ J ⊔ S, be the basis bundles: the boundary bundles 𝒪(D_j) and the chosen lifts of a basis of the characters. For a nonzero rational vector e_{z,i} of L_i over z put

⟨L_i, λ_z(g)⟩ = −Σ_v log ‖e_{z,i}·g_v‖_v (TeX 3920).

Then λ_z(g) = (u(z·g), a_z(g)) (TeX 3937–3939), and λ_z(γk) = 𝐡_k(z·γ) for γ ∈ G(F) (TeX 3943, used at 4612). For k = 1 this is (13.1).

## Conventions, compared with the source

| Item | Source | Lean |
|---|---|---|
| Action | On the right: z·g, and e·(hg) = (e·h)·g | `MulAction Gᵐᵒᵖ`, written `x <• g` |
| Absolute value | Normalized by Haar measure (TeX 1040–1041) | Norm at finite and real places, its square at complex places |
| Height | Product of ‖e_x‖_v⁻¹ (TeX 1054) | `homOhcLog`, with the negative sum of logarithms |
| Transported metric | ‖e·k_v‖_v, the norm of the moved vector (TeX 1650) | The same. ‖e‖_k = ‖e·k‖ |
| Rational shift | 𝐡_{γk}(x) = 𝐡_k(x·γ) (TeX 1656) | `hom_ohc_height_transport` |
| Stabilizer | e·(hg) = χ(h)(e·g) (TeX 3926) | `hom_ohc_shift`: e·h = χ(h)e is the definition of χ(h) |
| Shift (13.2) | λ_z(hg) = λ_z(g) − Log_z(h), Log_z(h)(χ) = log \|χ(h)\| (TeX 3932–3934) | λ(e, hg) = λ(e, g) − Σ_v log \|χ_v(h)\| |
| Boundary | u_j(y) = −Σ_v log ‖s_j(y_v)‖_v, s_j invariant (TeX 1102–1104, 3937–3938) | `homOhcBoundary`, s(x·g) = s(x)·g |

No inverse occurs in (13.1)–(13.2). In the example the action itself is M·g = g⁻¹Mg, which is a right action. The minus sign in (13.2) comes only from the negative logarithm in the height. If one uses the dual bundle, χ is replaced by χ⁻¹ and the coordinate changes its sign.

## The proof

1. **Associativity.** (e·γ)·k_v = e·(γk)_v for every vector e. So λ(e·γ, k) = λ(e, γk) (`hom_ohc_log_act`).
2. **Independence of the vector.** The height of z·γ is computed with some rational vector e' over z·γ, and e_z·γ is another. They differ by c ∈ F^×, since L_{zγ}(F) is a line. Hence ‖e'·k_v‖_v = |c|_v ‖(e_z·γ)·k_v‖_v at every place. The equality fails at single places. It holds for the sum, because Σ_v log |c|_v = 0 (`hom_ohc_log_smul`, `hom_ohc_log_fiber`).
3. **Boundary coordinates.** Take e_z = s_j(z). Since s_j is invariant, s_j(z·g_v) = s_j(z)·g_v, and −Σ_v log ‖s_j(z·g_v)‖_v = λ(s_j(z), g) (`hom_ohc_boundary`).
4. **Character coordinates.** Here a_z(g) = λ(e_{z,i}, g) is the definition (TeX 3939). Steps 1 and 2 apply directly.
5. **Assembly.** The coordinates are collected by V ≃ (J ⊕ S → ℝ) ≃ (J → ℝ) × (S → ℝ), which is t ↦ (t_D, t_U) (TeX 920).

If the section is only semi-invariant, s(x·g_v) = d_v(s(x)·g_v), then its coordinate is λ(s(x), g) − Σ_v log |d_v| (`hom_ohc_semi`). The case d = 1 is step 3.

## Line bundles in Lean

A line bundle is represented by the set L^× of pairs of a point and a nonzero vector over it, over F and over each F_v. Scalars and the group act on it. This avoids the types L_x that depend on the point. `HomOhcBundle` has the following fields.

| Fields | Meaning |
|---|---|
| `frame`, `line`, `lineV` | L_x(F) has a nonzero vector. Two nonzero vectors over one point are proportional, over F and over F_v |
| `base_act`, `baseV_act`, `linear` | The linearization: the action covers the action on U and is linear on fibers |
| `baseV_map`, `map_smul`, `map_act` | Compatibility of F and F_v |
| `norm_pos`, `norm_smul` | A local norm on each fiber |
| `norm_finite` | For e rational and g adelic, ‖e·g_v‖_v = 1 for almost all v |

No field relates norms at two group elements, and no field mentions a sum over places. By `norm_smul`, the norms of two rational vectors over one point differ at single places by |c|_v, so the height match is false place by place for a general choice of vectors.

## Main statements

| Declaration | Statement |
|---|---|
| `HomOhcPlaces`, `homOhcNumberField` | Normalized absolute values with the product formula. The instance for a number field, on its actual completions |
| `HomOhcBundle`, `HomOhcSection`, `HomOhcAdelic` | The local data |
| `homOhcLog`, `homOhcHeight`, `homOhcVector` | λ(e, g), ⟨L, 𝐡_k(x)⟩ and 𝐡_k(x) |
| `hom_ohc_height_orbit` | ⟨L, 𝐡_k(z·γ)⟩ = λ(e_z, γk) |
| `hom_ohc_height_transport` | 𝐡_{γk}(x) = 𝐡_k(x·γ) |
| `hom_ohc_shift` | (13.2) in one coordinate, with the scalars χ_v(h) derived |
| `hom_ohc_semi`, `hom_ohc_boundary` | Coordinates of semi-invariant and of invariant sections |
| `hom_ohc_height_match` | **`HomHeightMatch` from the local data** |
| `hom_ohc_quadric_match` | **`HomHeightMatch` for T\SL₂**, with explicit u and a_z |
| `hom_ohc_quadric_boundary_finite` | On the quadric, the sum for u(y) has finite support at every y ∈ U(𝔸) |
| `hom_ohc_quadric_rows` | u(z₀·g) = h(p) + h(q) and a(g) = −h(p), for the rows p and q of g ∈ SL₂(𝔸) |
| `hom_ohc_quadric_torus` | (13.2) for h = diag(t, t⁻¹), with one factor log \|t_v\|_v for each place |
| `hom_ohc_quadric_values` | (u, a) takes the values (0, 0), (H, −H), (H, 0) with H > 0 on one rational orbit |

## Hypotheses of `hom_ohc_height_match`

| Hypothesis | Meaning | Status |
|---|---|---|
| `Pl : HomOhcPlaces F K` | Places and the product formula | proved for number fields, `homOhcNumberField` |
| `B : ∀ i, HomOhcBundle …` | **The geometric premise.** Linearizations of the basis bundles, and their adelic metrics | open. Proposition 1.1, Step 4 (TeX 881–895), which cites Knop, Kraft and Vust, *The Picard group of a G-variety* ([43] in the bibliography of v1). Source of `norm_finite`: the metrics come from integral models (TeX 1049–1050), and for the translate by g_v the proof of Lemma 4.1 (TeX 1671–1673) |
| `s : ∀ j, HomOhcSection …` | The canonical section of 𝒪(D_j) has no zero on U and is invariant | open. TeX 893–895 |
| `T : HomOhcAdelic …` | U(𝔸) with the action of G(𝔸), given by components, and the diagonal embedding of U(F) | open, elementary for an actual restricted product |
| `hr` | G(F) → G(𝔸) is injective | elementary |
| `b` | The values on the basis bundles are coordinates on the dual Picard space | open. Proposition 1.1 |
| `w`, `hw` | A choice of rational vectors over the representatives z | exists by `frame` |

**Why the geometric premise is external.** Mathlib v4.19.0 has no linearized line bundles on varieties, no adelic metrics, and no Picard groups of smooth compactifications.

Over U alone, the linearized bundles could be built from the action. For a character χ of H, the bundle L_χ is the quotient of 𝔾_a × G by (t, hg) ~ (χ(h)t, g), with the right action of G (TeX 846–856). This was not done here. The following parts depend on the compactification X:

* the adelic metrics, which are restrictions of metrics on X (TeX 1049–1050);
* the boundary sections, which are the canonical sections of the 𝒪(D_j) (TeX 893–895);
* the fact that the bundles come from a basis of Pic(X)_ℚ and are linearized on X (TeX 881–895).

## The example

Let U = T\SL₂ for the diagonal torus T. It is the set of pairs p ≠ q in ℙ¹, which is the complement of the diagonal D in ℙ¹ × ℙ¹. In Lean it is the affine quadric of 2 × 2 matrices M with trace 1 and determinant 0, where M is the projection on the line p along q. The group acts by M·g = g⁻¹Mg. The Picard group of ℙ¹ × ℙ¹ has rank 2, with basis 𝒪(D) = 𝒪(1, 1) and 𝒪(−1, 0). The stabilizer T acts on the fiber of 𝒪(−1, 0) at z₀ by a generator of its characters. So r = 1 and s = 1.

* The metric on 𝒪(D) is ‖s_D(M)‖_v = 1/max |M_ij|_v. Hence u(y) = Σ_v log max |(y_v)_ij|_v.
* The metric on 𝒪(−1, 0) is the maximum norm on row vectors. Hence a_z(g) = −Σ_v log max |(w_z·g_v)_i|_v.
* SL₂(𝔸) and U(𝔸) are the families of local points that are integral at almost all places. Almost all norms are one because an integral element of SL₂ preserves the maximum norm, and an integral matrix of trace one has norm one.
* All fields of `HomOhcBundle`, `HomOhcSection` and `HomOhcAdelic` are proved, over every number field and its completions.
* The elements with rows (1, 2), (0, 1) and (1, 0), (2, 1) give the values (H, −H) and (H, 0), where H = Σ_v log max(1, |2|_v) > 0. So the boundary and the character coordinate both vary, and neither is a function of the other.

This is the situation of the remark `rem:characters` (TeX 1141–1147), where the boundary coordinates do not determine 𝐡. The pair is an example for §13 only. A maximal torus of SL₂ has trivial derived group, and the reduction used in §14 does not cover it (TeX 4543–4549).

## Limits

1. The instance for the spherical varieties of the manuscript was **not** built. The instance T\SL₂ over a number field was built.
2. In the example, the identification of U with the open subset of ℙ¹ × ℙ¹, and of the two bundles with 𝒪(1, 1) and 𝒪(−1, 0), is explained in docstrings. It is not a Lean statement about schemes. The basis of the dual Picard space is the parameter `b`.
3. The adelic sets have no topology or measure here. `HomHeightMatch` does not ask for them. Measurability of u and a_z is required separately, by the field `measurable_u` of `AdelicData` and the hypothesis `hchr` of `hom_smoothed_identity`.
4. Continuity of the metrics is not a field, since it is not used. Lemma 4.1 needs it.
5. `hom_ohc_shift` derives χ_v(h) for one h. It does not assemble the homomorphism Log_z, and it does not instantiate `HomPeriodModel.shift`.
6. Metrics induced on tensor products and on −K_X (TeX 1057–1070) are not treated. They are needed for κ(𝐡) = log H, not for `HomHeightMatch`.
7. Finite support of the sum u(y) at **every** y ∈ U(𝔸) is a further condition on `T` and the metrics. The data here give it only at the points z·g with z rational. Elsewhere `homOhcBoundary` is 0 by convention if the support is infinite. The condition is needed in `AdelicData`, whose fields `u`, `bounded` and `volume` concern all of U(𝔸). It is proved only for the quadric (`hom_ohc_quadric_boundary_finite`).

## To plug into `hom_smoothed_identity`

That theorem takes `HomHeightMatch H.chart H.ξ H.u act chr pt F.h F.orbit`. Here J = Fin r, Z = S → ℝ and K = G(𝔸). The following identifications are needed.

| Identification | Status |
|---|---|
| `H.chart = homOhcSplit b` | free. Every V ≃ (J → ℝ) × (S → ℝ) has this form for some `b` |
| `H.u = homOhcBoundary B s T` | to be made |
| `F.h = homOhcVector b B` | to be made |
| `F.orbit k x = H.ξ (T.diag x <• k)` | to be made |

The maps `act`, `chr` and `pt` are then those in the conclusion of `hom_ohc_height_match`. The same `act` and `pt` must be used in `HomRationalOrbits` and `HomUnfoldingData`.

## Proposed integration (not made)

Import line for `Manin.lean`:

```lean
import Manin.HomOrbitHeightCompatibility
```

Register rows (id, kind, status, source, lean, requires, description; tab separated). The open row `hom-height-match` becomes a reduction to the open rows `hom-linearized-bundles` and `hom-adelic-points`.

```
hom-linearized-bundles	data	open	Proposition 1.1, §1	Manin.HomOhcBundle	geometry	Linearized basis bundles with adelic metrics, invariant boundary sections, and the coordinates b on the dual Picard space
hom-adelic-points	data	open	§1	Manin.HomOhcAdelic	geometry	Adelic points of U by components, with the action of G(A), the diagonal embedding of U(F), and G(F) embedded in G(A)
hom-ohc-places	data	checked	§1	Manin.homOhcNumberField	-	Normalized absolute values on the completions of a number field with the product formula
hom-ohc-orbit	lemma	checked	(13.1)	Manin.hom_ohc_height_orbit	-	One coordinate of the transported height on a rational orbit
hom-ohc-shift	lemma	checked	(13.2)	Manin.hom_ohc_shift	-	Shift of one coordinate under the stabilizer, with its local characters
hom-ohc-boundary	lemma	checked	§13	Manin.hom_ohc_boundary	-	Boundary coordinates from invariant sections
hom-height-match	reduction	checked	(13.1)	Manin.hom_ohc_height_match	hom-linearized-bundles,hom-adelic-points,hom-ohc-places,hom-ohc-orbit,hom-ohc-boundary	Heights of rational points as transported orbit coordinates
hom-ohc-example	lemma	checked	§13	Manin.hom_ohc_quadric_match	hom-ohc-orbit,hom-ohc-boundary	The height match for the torus quotient of SL2, with all data constructed
hom-ohc-finite	lemma	checked	§1	Manin.hom_ohc_quadric_boundary_finite	-	Finite support of the boundary sum at every adelic point of the quadric
hom-ohc-rows	lemma	checked	§13	Manin.hom_ohc_quadric_rows	-	Both coordinates on the adelic orbit of the base point from the rows of g
hom-ohc-torus	lemma	checked	(13.2)	Manin.hom_ohc_quadric_torus	hom-ohc-shift	The shift under the diagonal torus, with one factor for each place
hom-ohc-values	lemma	checked	§13	Manin.hom_ohc_quadric_values	hom-ohc-places,hom-ohc-rows	Boundary and character coordinates vary independently on a rational orbit
```

`hom-ohc-example` applies `hom_ohc_height_match`, but to data that are all constructed. So it must not require an open row. It lists the two lemmas on which the match rests, and at integration also its helper rows.

`check.py` asks for a row for every theorem name. The file has 49 theorems, and the rows above cover 9 of them. The other **40 helper theorems still need rows** at integration.

## Checks

Base: `3128318`, Lean 4.19.0, Mathlib v4.19.0. From `manin/`, with `LEAN_PATH` set to the compiled packages and project files:

```
lean -j1 Manin/HomOrbitHeightCompatibility.lean
```

Exit code 0, no errors and no warnings, 76 s elapsed and 24 s of processor time.

The same check on a copy, which differs only in one line break in a docstring, followed by `#print axioms` for all 95 named declarations and by an application of `hom_ohc_quadric_match` to F = ℚ, also gave exit code 0. Each declaration depends on a subset of `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

`lake build`, `check.py` and `Audit.lean` were **not** run, since the module is not yet imported or registered.

## Review

The reviewer was a separate agent that wrote none of the proofs and fixed the expected statements from the manuscript before it opened the Lean file. The same lead session directed both.

**Pass with notes.** No error was found in the Lean file. The reviewer repeated the Lean check and the axiom report, with exit code 0, and proved eight tests of its own in a scratch copy. Among them are the transitivity of SL₂ on the quadric over any field, the exact stabilizer of the base point, the agreement of the integrality condition with the local integers of the completions, and the fact that the height vectors of two rational points are (H, −H) and (H, 0).

The notes concerned docstrings, a false sentence here on the existence of linearizations, the finite support of u, the interface with `hom_smoothed_identity` and the register rows. They were corrected afterwards. The proof of `hom_ohc_quadric_boundary_finite` was taken from the reviewer's tests, so this theorem had no separate review.

Not reviewed: a full build, and the cited theorem of Knop, Kraft and Vust itself. The identification of the quadric with an open subscheme of ℙ¹ × ℙ¹ was checked by hand, not in Lean.
