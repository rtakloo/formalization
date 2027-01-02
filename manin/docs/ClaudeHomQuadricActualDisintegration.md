# Equation (13.5) on the actual split orbit (ℙ¹ × ℙ¹) \ Δ

Issue: [rtakloo/formalization#99](https://github.com/rtakloo/formalization/issues/99). Lean file: [HomQuadricActualDisintegration.lean](../Manin/HomQuadricActualDisintegration.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), TeX 1159–1211 and 4024–4058. TeX lines refer to `Manin-tori.tex`. It applies [the measures of #51](ClaudeHomQuadricHaarNormalization.md) and [the mass of #82](ClaudeHomQuadricTamagawaMass.md) to [the scheme orbit of #81](ClaudeHomQuadricSchemeOrbit.md), with the topology and the metric of [#94](https://github.com/rtakloo/formalization/issues/94).

F is a number field, X = ℙ¹ × ℙ¹ over F, U = X \ Δ and T = {diag(t, t⁻¹)}.

**Result.** (13.5) holds for U = T\SL₂, for the morphisms Spec 𝔸_F → U, with the intrinsic max metric of −K_X. There is no hypothesis in the final statement `hom_qad_number_field`. Proposition 13.1, other orbits, (13.6) and §15 are not treated.

| Status | Content |
|---|---|
| Proved | `hom_qad_quotient`, `hom_qad_fiber`: SL₂(𝔸_F) → U(𝔸_F), from the scheme morphism of #81, is surjective, continuous and open, and its fibers are the free orbits of 𝔸_Fˣ |
| Proved | `hom_qad_group_borel`, `hom_qad_torus_borel`, `hom_qad_points_borel`, `hom_qad_local_borel`: the Borel σ-algebras of the three adelic spaces and of U(F_v) are those of #51 |
| Proved | `hom_qad_chart`, `hom_qad_frame_norm`, `hom_qad_metric`: the local measure ‖∂_u ∧ ∂_w‖ du dw of the intrinsic metric, and its comparison with #51 |
| Proved | `hom_qad_specified`: ν on U(𝔸_F), θ on 𝔸_Fˣ and dg on SL₂(𝔸_F) exist and are unique |
| Proved | `hom_qad_tamagawa_haar`, `hom_qad_theta_haar`: dg and θ are Haar measures of the topological groups SL₂(𝔸_F) and 𝔸_Fˣ. dg is left and right invariant |
| Proved | `hom_qad_density`: the density is exp(+κ(λ(g))) |
| Proved | `hom_qad_disintegration`, `hom_qad_measure`: (13.5) on SL₂(𝔸_F) |
| Proved | `hom_qad_disintegration_quotient`: (13.5) modulo T(F) |
| Proved | `hom_qad_fiber_mass`: the fibers of log \|·\| on T(F)\T(𝔸_F) have the mass τ(T) = 1 |
| Proved, no hypothesis | `hom_qad_number_field`: for every F, ρ is the residue, ν, θ and dg exist, dg and θ are Haar measures, both forms of (13.5) hold, D and Ω exist, and the fibers have mass one |
| Open | The period model and (13.4) for this orbit, vol([SL₂]) = 1 (#100), Proposition 13.1, other orbits |

## The spaces

| Space | Lean | Topology |
|---|---|---|
| SL₂(𝔸_F) | `HomQadGroup F`, matrices over the ring 𝔸_F | the four entries in 𝔸_F |
| T(𝔸_F) | `HomQadTorus F` = 𝔸_Fˣ | the unit topology of Mathlib |
| U(𝔸_F) | `HomQacAdele F` (#94), morphisms Spec 𝔸_F → U over F | evaluation of the regular functions (#94) |
| U(F_v) | `HomQacLocal F v` (#94) | the same |

𝔸_F is `AdeleRing (𝓞 F) F` of Mathlib. Each space has its Borel σ-algebra. On U(𝔸_F) and U(F_v) the topology `homQacTop`, the σ-algebra `homQadBorel` and `hom_qad_borel_space` are local instances, which a file that uses them must activate. The groups are locally compact with a countable base. ι(t) = diag(t, t⁻¹) is a closed embedding (`hom_qad_torus_embedding`).

- `homQadProj F g` is the composite Spec 𝔸_F → SL₂ → U, where SL₂ → U is `homQsoProj` of #81. In the matrices of #51 it is g ↦ g⁻¹z₀g (`hom_qad_family_proj`).
- **Orientation.** T acts on the left of SL₂, and g and g' have the same image if and only if g' = ι(t)g for exactly one t. SL₂(𝔸_F) acts on U(𝔸_F) from the right.
- The map is open by the open mapping theorem for transitive actions in Mathlib (`isOpenMap_smul_of_sigmaCompact`). So U(𝔸_F) has the quotient topology of 𝔸_Fˣ\SL₂(𝔸_F). Surjectivity uses the section of #51. All of U(𝔸_F) is one orbit.

## The measures

All are formed with the same dx_v, `homQhnDual` of #51. As there, that dx_v is self-dual for the character of TeX 1159–1160 is the statement of the manuscript. Only the values are used.

| Object | Lean | Definition |
|---|---|---|
| dω_{H,v} on U(F_v) | `homQadMetric` | ‖∂_u ∧ ∂_w‖ du dw in the coordinates ([u : 1], [w : 1]) |
| ν on U(𝔸_F) | `HomQadNu` | ρ ∏_v λ_v⁻¹ dω_{H,v}, TeX 1205–1211 |
| θ on 𝔸_Fˣ | `HomQadTheta` | ρ⁻¹ ∏_v λ_v \|t\|⁻¹ dt |
| dg on SL₂(𝔸_F) | `HomQadTamagawa` | ∏_v \|da ∧ db ∧ dd / b\|_v |

- **The local metric.** ‖·‖ is the norm `homQihMetric` on the fiber of the anticanonical sheaf at the point of X(F_v). ∂_u ∧ ∂_w is the vector with the coordinate 1 in the dual frame of du ∧ dw. By `hom_qad_chart` the point of U(F_v) with the coordinates (u, w) maps to ([u : 1], [w : 1]), and there σ = (u − w)² ∂_u ∧ ∂_w for the section σ of #94. So ‖∂_u ∧ ∂_w‖ = ‖σ‖ |u − w|⁻², which is dω_{H,v} = ‖σ‖ |σ^∨| of the manuscript. Its value is max(|u|, 1)⁻² max(|w|, 1)⁻².
- **The chart.** `homQadMetric` is the image of a measure on F_v², and misses only the points with a coordinate at infinity. They have mass zero: the chart sends the diagonal u = w to z₀ by convention, and the diagonal is null for a Haar measure (`hom_rmj_diagonal_null`). That the measure does not depend on the chart rests on the transformation law. The transformation law of this measure under SL₂(F_v) is `hom_rmj_quadric_metric` of #47.
- **Products.** `HomQadProduct` defines a restricted product measure by its components. For U(𝔸_F) they are the restrictions along F_v ← 𝔸_F, and the integral sets at the finite places are the points that extend to the model Spec A(𝓞_F). At the infinite places there is no condition.
- ρ is the residue of ζ_F at 1 (`HomQhnResidue`, proved in #82), and λ_v = (1 − N(v)⁻¹)⁻¹ at the finite places. That L(s, P_U) = ζ_F(s) for P_U = ℤ is on paper, as in #51.

## The theorem

For every c ∈ F*, every measurable f ≥ 0 and every choice of g_y over y ∈ U(𝔸_F),

∫ f(g) dg = ∫ H(y) ∫ f(ι(t) g_y) dθ(t) dν(y).

H(y) = ∏_v ‖cσ(y_v)‖_v⁻¹ is the height of #94. It does not depend on c. By `hom_qad_density` H = exp(κ(λ(g))) at every g over y, where κ(λ(g)) is by definition 2u(z₀·g). The manuscript defines h_z(g) by the norm of e_z·g. That this is the same exponent uses that σ is invariant under SL₂, which is `hom_qah_invariant` of #89. This step is not restated here. The sign is +. The measurability of y ↦ g_y is not needed, since θ is invariant.

**Modulo T(F).** Let D be a measurable fundamental domain for Fˣ in 𝔸_Fˣ and Ω one for ι(Fˣ) in SL₂(𝔸_F). For f on ι(Fˣ)\SL₂(𝔸_F),

∫_Ω f(g) dg = ∫ H(y) ∫_D f(ι(t) g_y) dθ(t) dν(y).

So d_r h is the measure of θ on T(F)\T(𝔸_F). For every Borel set B ⊆ ℝ

θ({t ∈ D : log |t| ∈ B}) = vol(B).

So the image of θ on D under log |·| is Lebesgue measure. This is the mass that gives the factor τ(T) in the unfolding (13.4). (13.5) itself contains no τ. Here ρ must be the residue. In the first identity any ρ ≠ 0 may be used, since ν contains ρ and θ contains ρ⁻¹.

## How it is proved

1. The bijections of #81 and #94 with the matrix families are equivalences of measurable spaces.
2. Under them the specifications of ν, θ and dg correspond to those of #51 (`hom_qad_nu_iff`, `hom_qad_theta_iff`, `hom_qad_tamagawa_iff`). The general statement is `hom_qad_product_iff`.
3. `hom_qhn_right_haar` of #51 gives the identity for one section. The invariance of θ gives it for every choice of g_y.
4. The local measure da ∧ db ∧ dd / b is preserved by g ↦ g⁻¹, so dg is also left invariant. A σ-finite invariant Borel measure that is not zero is a Haar measure on these groups.
5. The fundamental domain D gives one in SL₂(𝔸_F), by the coordinate t of g = ι(t) σ(y).
6. The fiber mass is `hom_qtm_mass_one` of #82.

(13.5) is not a premise at any step. In #51 it is derived from the identity at each place.

## Remaining premises

None in `hom_qad_number_field`. The other theorems take ν, θ, dg, D and Ω with their defining properties as arguments. They exist by `hom_qad_specified` and `hom_qad_domain`.

**Literature.** No external theorem is assumed.

## Limits

1. Only U = T\SL₂ with the split torus is treated. Here the stabilizer is unimodular, so left and right Haar measures of T(𝔸_F) agree. The example does not test the orientation for a stabilizer that is not unimodular.
2. The period model `HomPeriodModel` and the unfolding (13.4) are not constructed for this orbit. So Proposition 13.1 is not proved, also not for this orbit.
3. vol(SL₂(F)\SL₂(𝔸_F)) = 1 is not proved or used.
4. (13.6), Brauer evaluations, §15 and asymptotics are not treated.
5. Smoothness of the quotient and a quotient measure on a quotient space are not stated. Measures on quotients are given by fundamental domains.

## Proposed register and import lines

For the bootstrap integrator; no shared file was changed.

- `import Manin.HomQuadricActualDisintegration` in `Manin.lean`, after #81, #82 and #94.
- `hom_qad_quotient`, `hom_qad_fiber`, `hom_qad_points_borel`, `hom_qad_chart`, `hom_qad_metric`, `hom_qad_specified`, `hom_qad_tamagawa_haar`, `hom_qad_theta_haar`, `hom_qad_density`, `hom_qad_disintegration`, `hom_qad_disintegration_quotient`, `hom_qad_fiber_mass`, `hom_qad_number_field`: checked, no premise. Prerequisites: `hom_qso_u_torsor`, `hom_qso_adelic_borel`, `homQacComponents`, `hom_qac_number_field`, `hom_qac_frame`, `hom_qhn_right_haar`, `hom_qhn_specified`, `hom_qtm_residue`, `hom_qtm_mass_one`.
- (13.5) for the split quadric orbit: checked. (13.5) in general, and Proposition 13.1: open.

## Checks

- Lean 4.19.0, in `manin/`: `lake env lean -j1 Manin/HomQuadricActualDisintegration.lean`, with `-R` to a source folder outside the checkout. Exit code 0, no errors or warnings.
- `#print axioms Manin.hom_qad_number_field`: only `propext`, `Classical.choice` and `Quot.sound`.
- Axioms of all 138 constants of the module, with `CollectAxioms`: 132 use only these three. The other 6 are `_cstage1` constants that the compiler generates from definitions. They show `lcProof`, and no other constant uses them.
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in the file.
- Base of the check: bootstrap `7eae0b1` with #81 `ef277b4`, #82 `9a79123` and #94 `63d49f2`. The files of #81, #82 and #94 in bootstrap `0e41c91` are the same. The imports were compiled before, in the bootstrap checkout, and not again here. The file imports modules that are not in the Claude branch, so it does not compile on that branch alone.
- Review: a separate agent, which did not write the proofs, fixed its expected statements from the TeX first. It compared definitions and types, repeated the Lean check and the axiom lists, and applied the results to indicators of sets and to F = ℚ. Verdict: pass with corrections, all in wording. They are included, and the Lean check was repeated after them.
- Not run: a full `lake build` and `check.py`.
