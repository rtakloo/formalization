# The metric law on a restricted product, and for T\SL₂ over a number field

Issue: [rtakloo/formalization#47](https://github.com/rtakloo/formalization/issues/47). Lean file: [HomRestrictedMetricJacobian.lean](../Manin/HomRestrictedMetricJacobian.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. Base: `22cd34b`. It continues [the local law](ClaudeHomLocalMetricJacobian.md) and [the quadric](ClaudeHomQuadricOrbitHeightInstance.md).

**Is the field `metric` of `HomRhdData` discharged? For one family, yes:** U = T\SL₂, over every number field, with the metric of 𝒪(2, 2) on ℙ¹ × ℙ¹. For the other orbits of the manuscript it is open. Equation (13.5) itself is not proved here, for any orbit.

| Status | Content |
|---|---|
| Proved | `hom_rmj_pi`: the law for a finite product of places, from the local laws, for finite measures |
| Proved | `hom_rmj_exists`, `hom_rmj_unique`: the restricted product measure of finite measures ν_v on Y_v with ν_v(S_v) = 1 at almost all places, for a countable set of places |
| Proved, from local hypotheses | `hom_rmj_restricted`: the law on the restricted product, from the local laws and the conditions `HomRmjUnits` at almost all places. Each Y_v is a single G_v-orbit, the measures are finite, and ν_v(S_v) = 1 at almost all places |
| Proved, no hypothesis on measures left | `hom_rmj_quadric_metric`: the local law on the quadric, for every locally compact nontrivially normed field |
| Proved, no hypothesis on measures left | `hom_rmj_number_field`: the law on U(𝔸) over a number field, for the orbit map and the heights of `HomQuadricOrbitHeightInstance` |
| Open | The convergence factors, the constant in (13.5) (`HomRhdNormalized`), Tamagawa measure, Proposition 13.1, and the other orbits Ω_z |

## The finite product

Let ν_v satisfy the law with exponent c_v, and let x = (x_v). The image of ∏ ν_v under right translation by x is the product of the images. So its density at the point of g is

∏_v exp(c_v(g_v) − c_v(g_v x_v⁻¹)) = exp(∑_v c_v(g_v) − ∑_v c_v(g_v x_v⁻¹)).

Each place gives one factor, and the inverse is that of the local law. The measure is `Measure.pi` of Mathlib.

## The restricted product

`HomRmjSpace S` is the set of families y with y_v ∈ S_v at almost all places. `HomRmjProduct S ν M` says that M is the restricted product measure: for every finite T with ν_v(S_v) = 1 outside T, the restriction of M to the families that are integral outside T has the image ∏_{v ∈ T} ν_v in the components at T.

- **Existence.** M is a sum over the finite sets T of the places where y_v ∉ S_v. Each term is a product measure, ν_v on the complement of S_v for v ∈ T and ν_v on S_v for v ∉ T. The finitely many places with ν_v(S_v) ≠ 1 always belong to T and carry the full ν_v.
- **Uniqueness.** Two such measures agree on the boxes in each stage.

The normalization ν_v(S_v) = 1 at almost all places is a hypothesis. The manuscript allows a convergent product of masses (TeX 1462–1468). This changes M by a constant, and the law does not depend on a constant. The comparison is not in Lean.

`HomRmjUnits` contains the conditions at almost all places:

| Field | Meaning |
|---|---|
| `orbit` | z·x is integral for x ∈ G(𝒪_v) |
| `lift` | Every integral point is z·x with x ∈ G(𝒪_v). The manuscript uses Lang's theorem and smooth lifting (TeX 3998–4001) |
| `stable` | G(𝒪_v) preserves the integral points |
| `height` | c_v(g) = 0 if z·g is integral |

They concern single places, and no field mentions a measure. For the quadric they are proved (`hom_rmj_quadric_units`).

The global law follows by comparing both sides at each stage T that contains the finitely many places where x or x⁻¹ is not integral, the mass is not one, or a condition of `HomRmjUnits` fails. There the density is the finite product over T. `hom_rmj_height_finite` and `hom_rmj_density_product` state that the exponent is a finite sum and the density a finite product, at every adelic point.

## The quadric at one place

U is the quadric of 2 × 2 matrices M with trace one and determinant zero, M·g = g⁻¹Mg, and z₀ = diag(1, 0), as in #46.

- **Coordinates.** M is the projection on the line of (u, 1) along the line of (w, 1), for u ≠ w. The diagonal and the two lines at infinity have measure zero.
- **Action.** g acts on u and on w by the same Möbius map τ. The Jacobian is |τ′(u)| |τ′(w)|.
- **Top tangent vectors.** The form (u − w)⁻² du ∧ dw is invariant. Let ω^∨ be the dual bivector. A top tangent vector is written s ω^∨, and SL₂ acts on the point only. So ∂_u ∧ ∂_w = (u − w)⁻² ω^∨. This identification is a convention of the model, as for the projective line. The derivative of τ is computed in `hom_lmj_moebius_deriv`, one variable at a time.
- **Metric.** ‖ω^∨‖ = (max |M_ij|)⁻². In the coordinates max |M_ij| = max(|u|, 1) max(|w|, 1)/|u − w| (`hom_rmj_max_chart`), so ‖∂_u ∧ ∂_w‖ = max(|u|, 1)⁻² max(|w|, 1)⁻² (`hom_rmj_frame_norm`). This is the metric of 𝒪(2, 2) with maximum norms.
- **Measure.** dν = max(|u|, 1)⁻² max(|w|, 1)⁻² du dw (TeX 1191–1197). It is finite (`homRmjQuadricFinite`).
- **Exponent.** h_z(g) = −log ‖e_z·g‖ = 2 log max |(z₀·g)_ij|.

## The adelic quadric

- **Places.** F is a number field, with the completions and the absolute values of `homOhcNumberField`. `hom_rmj_abs_number_field` proves that these are the factors by which multiplication changes Haar measure: |x| at a real place, |x|² at a complex place, and N(v)^{−v(x)} at a finite place. The report on the local law listed the last two as not proved.
- **Integral points.** U(𝒪_v) has positive measure at a nonarchimedean place. An integral M is z₀·g with g ∈ SL₂(𝒪_v), because a diagonal entry of M is a unit.
- **Measure.** `HomRmjAdelic Pl μ κ M`: M is the restricted product of κ_v ν_v, with constants κ_v ∈ (0, ∞) such that κ_v ν_v(U(𝒪_v)) = 1 at almost all places. Such κ and M exist, and M ≠ 0.
- **Exponent.** `hom_rmj_exponent`: 2u(z₀·g) = κ(λ(g)), where λ(g) = (u(z₀·g), a(g)) are the coordinates of #46 and κ = ⟨−K_X, ·⟩ = 2⟨D, ·⟩. This is h_z(g) = κ(λ_z(g)) of TeX 4003–4007. In Lean κ is defined as twice the first coordinate. That −K_X = 2D on ℙ¹ × ℙ¹ is on paper.

The character coordinate a does not occur in this exponent, since 𝒪(2, 2) = 2D and T is unimodular. So this example does not test the shift of c by a stabilizer character. The line B\SL₂ does, at one place, in `HomLocalMetricJacobian`.

## Tests

- `hom_rmj_weights`: over a finite set of places the law with the exponent ∑ n_v c_v holds if and only if every n_v is one.
- `hom_rmj_two_places`: for two places, which may have different completions, the law holds for c₀ + c₁. It fails for c₀ + 2c₁ (a density counted twice), for c₀ (a density omitted) and for −c₀ − c₁ (the sign).

The tests use a translation at one place and a set of positive measure on which max |M_ij| changes. They concern finite products, not the full restricted product.

## Remaining premises for (13.5)

1. **The constant.** `HomRhdNormalized` is open. It needs Haar measure on SL₂(𝔸) and T(𝔸), and the factors λ_v(P_U)⁻¹ and ρ_{P_U} of TeX 1205–1211. On paper ν_v(U(𝒪_v)) is 1 + 1/q times the square of the volume of 𝒪_v, so for vol(𝒪_v) = 1 at almost all places the product diverges without factors.
2. **Other orbits.** Y_v must be a single orbit of G(F_v), while U(F_v) can have several. An orbit with local charts of several pieces, or of higher dimension over a nonarchimedean field, needs the change of variables described in [the local report](ClaudeHomLocalMetricJacobian.md). Its conditions `HomRmjUnits` need integral models and the lifting of integral points.
3. **Other data.** Haar measures on SL₂(𝔸) and on the kernel of Log_z in T(𝔸), the period model `HomPeriodModel`, and the sections σ and d are not constructed here.

## Proposed register and import lines

For the bootstrap integrator; no shared file was changed.

- `import Manin.HomRestrictedMetricJacobian` in `Manin.lean`.
- `hom_rmj_pi`, `hom_rmj_exists`, `hom_rmj_unique`: checked.
- `hom_rmj_restricted`: checked, with premises: local laws, `HomRmjUnits`, transitive local actions, finite measures, S_v measurable and of mass one at almost all places, countably many places, and GA the restricted product with respect to the U_v.
- `hom_rmj_number_field`: checked. Prerequisites: `hom_rmj_restricted`, `hom_rmj_exists`, `hom_rmj_adelic_exists`, `hom_rmj_quadric_metric`, `hom_rmj_quadric_units`, `hom_rmj_abs_number_field`, `hom_rmj_exponent`, `hom_qoh_transitive`. The maps are those of `hom_qoh_package`, which is not used.
- (13.5) for T\SL₂: open: `HomRhdNormalized`, the Haar measures, the period model and the sections.

## Checks

- Lean 4.19.0, directly on the module and its compiled imports: `lake env lean -j1 Manin/HomRestrictedMetricJacobian.lean`. No errors or warnings.
- `#print axioms` on all 80 named declarations: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide`.
- A separate agent, which did not write the proofs, derived the expected statements from the TeX before reading the Lean file, compared them, repeated the Lean check, and applied the results at F = ℚ and at the places ℝ, ℚ₂. It also compared the local law with numerical integrals over ℝ and ℂ. It found no error in a Lean statement. Its corrections to this report and to two comments are included.
- A full `lake build` and `check.py` were not run. The file adds seven global instances: `homRmjQuadricMeasurable`, `homRmjQuadricFinite`, `homRmjFiniteProper`, `homRmjCompletionField`, `homRmjCompletionProper`, `homRmjPlacesCountable` and `homRmjAdelicMeasurable`. The integrator should watch for conflicts with other modules.
