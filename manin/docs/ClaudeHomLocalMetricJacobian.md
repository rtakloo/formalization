# The local Jacobian law of the metric measure in §13

Issue: [rtakloo/formalization#45](https://github.com/rtakloo/formalization/issues/45). Lean file: [HomLocalMetricJacobian.lean](../Manin/HomLocalMetricJacobian.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. Base: `35120eb`.

**Is the field `metric` of `HomRhdData` discharged for the adelic orbits? No.** The law is proved at one place, for two classes of actions. The restricted product over all places is open.

| Status | Content |
|---|---|
| Proved from additive Haar measure, with no extra transformation-law hypothesis | `hom_lmj_line_metric`: SL₂(K) on the projective line B\SL₂, for every locally compact nontrivially normed field K and every positive measurable homogeneous metric. This is the manuscript's own example, TeX 4050–4064 |
| Proved from additive Haar measure, with no extra transformation-law hypothesis | `hom_lmj_real`: a differentiable right action on a finite dimensional real vector space, with any positive measurable metric density, assuming that the orbit is a measurable set. The law has content only if the orbit has positive measure |
| Conditional reduction | `hom_lmj_smooth`: the same over any nontrivially normed field K, assuming the change of variables `HomLmjChange` for each translation, and that the orbit, ρ, the translations and abs(det D) are measurable |
| Conditional reduction | `hom_lmj_metric`: one chart of full measure, assuming the data `HomLmjFrames` and that the orbit is measurable |
| Open | The orbits Ω_z of the manuscript, their integral models and metrics, and the restricted product |

## The law

`HomRhdMetric act c ν` says that right translation by x maps ν to the measure with density exp(c(g) − c(g x⁻¹)) with respect to ν, at the point z·g. Here c = h_z, and h_z(g) = −log ‖e_z·g‖ (TeX 4005–4007) with e_z a top tangent vector at z.

Let dν = ‖∂_u‖ du in a chart (TeX 1191–1197). Let τ be right translation by x in this chart, and J = |det Dτ|.

1. The action on top tangent vectors gives ∂_u·x = det Dτ(u) ∂ at τ(u), so ‖∂_u‖ = ‖(∂_u·x)·x⁻¹‖ = J(u) ‖∂_{τ(u)}·x⁻¹‖. The inverse enters here.
2. So ∫ f(τ(u)) ‖∂_u‖ du = ∫ f(τ(u)) J(u) ‖∂_{τ(u)}·x⁻¹‖ du = ∫ f(v) ‖∂_v·x⁻¹‖ dv, by v = τ(u).
3. The density of the image of ν is therefore ‖m·x⁻¹‖/‖m‖, for any top tangent vector m at the point. For m = e_z·g it is exp(h_z(g) − h_z(g x⁻¹)).

This is `hom_lmj_map`, `hom_lmj_log` and `hom_lmj_metric`. The change of variables in step 2 is used for du only.

## What the structure `HomLmjFrames` assumes

It contains the space M of top tangent vectors with its action and norm, the base vector e_z, the chart, the translation τ and the Jacobian J. The fields that carry content are:

| Field | Meaning |
|---|---|
| `ratio_norm` | ‖m·x‖/‖m‖ depends only on the point of m (the action is linear on a line), and is measurable |
| `tangent` | ‖∂_u·x·g‖ = J(u) ‖∂_{τ(u)}·g‖, the linearized action |
| `change` | `HomLmjChange`: ∫_S J(u) f(τ(u)) du = ∫ f(u) du, for the coordinate measure |
| `null` | The points that leave the chart have measure zero |

No field mentions ν or its image, and none has the exponent. Given the other fields, `change` carries all the analytic content of the law: for a measurably embedded chart it is equivalent to the law at x, by a substitution (on paper). So `hom_lmj_metric` contributes the chain rule, the sign and the inverse. The structure does not say that J is a derivative; this is proved in the two instances (`HomLmjAction.deriv`, `hom_lmj_moebius_deriv`). The structure is not assumed in the two unconditional results. It is constructed there (`homLmjSmooth`, `homLmjFrames`).

## The model: SL₂(K) on the projective line

K is any locally compact nontrivially normed field: ℝ, ℂ, ℚ_p, and their finite extensions, and also positive characteristic.

- **Absolute value.** `homLmjAbs` is the factor by which multiplication changes additive Haar measure (`distribHaarChar` of Mathlib). It equals |a| on ℝ (`hom_lmj_abs_real`). On ℂ it is the square of the usual absolute value, and on a nonarchimedean field it is q^{−v(a)}; these two facts are not in the file.
- **Space and action.** The points are row vectors v up to scalars, and g acts by v ↦ v g. The base point is z = [0 : 1], with stabilizer B, the upper triangular group (`hom_lmj_fiber`).
- **Top tangent vectors.** The tangent line at [v] is ℓ^{−2}, with ℓ = K v. A vector is written as a pair (v, s), for s v^{−2}. Since det g = 1, g maps (v, s) to (v g, s). This identification is a convention of the model. The link to derivatives is proved in the chart: the Jacobian used is |τ′(u)|, with τ(u) = (a u + c)/(b u + d) and τ′(u) = (b u + d)⁻² (`hom_lmj_moebius_deriv`), and h_z(g) = −log ‖τ_g′(0) ∂_u‖ when z·g is in the chart (`hom_lmj_height_deriv`).
- **Metric.** H is any positive measurable function on nonzero vectors with H(a v) = |a| H(v). Continuity is not assumed. The norm is ‖s v^{−2}‖ = |s| H(v)⁻², and dν = H(u, 1)⁻² du. For H = max(|v₁|, |v₂|) the density is max(|u|, 1)⁻², which is not constant (`hom_lmj_density_nonconstant`).
- **Change of variables.** `hom_lmj_moebius` proves ∫ |b u + d|⁻² f(τ(u)) du = ∫ f(u) du over K. Mathlib v4.19.0 has the theorem for differentiable maps only over ℝ. The proof here integrates f(v₁/v₂) ψ(v₂) over K², where SL₂(K) preserves the measure (`hom_lmj_plane`), in the coordinates v = (t u, t).
- **Exponent.** h_z(g) = 2 log H(last row of g) (`hom_lmj_line_height`).
- **Stabilizer character.** For h = (a, b; 0, a⁻¹), h_z(h g) − h_z(g) = −2 log |a| (`hom_lmj_line_shift`). This is the formula of TeX 4057. It is not zero for some h (`hom_lmj_character_nontrivial`).

## Compatibility with (13.5)

`hom_lmj_line_invariant`: for every s-finite right invariant measure θ on B(K), the measure e^{+h_z(g)} dν(y) dθ(h) in the coordinates g = h σ(y) is right invariant on SL₂(K). It uses `hom_rhd_right_invariant` with the law proved here. This is the positive exponent of (13.5) at one place. It is not the identity (13.5): the constant is not computed, a nonzero θ is not constructed, and no Haar measure on SL₂(K) is compared.

## Tests

With x = diag(s⁻¹, s) and |s| > 1, the density near z is |s|². Both tests give |s|⁻² there.

- `hom_lmj_reversed_sign`: the law fails for −h_z.
- `hom_lmj_reversed_inverse`: the law fails with x in place of x⁻¹, that is, with the density exp(h_z(g) − h_z(g x)).

They hold for every K, for the metric max(|v₁|, |v₂|), on a set of finite positive measure (`hom_lmj_test_set`).

## Remaining premises

1. **Change of variables over a nonarchimedean field in dimension n.** For an orbit of dimension n over K, `hom_lmj_smooth` and `hom_lmj_metric` need
   `∀ g, HomLmjChange μ S (τ g) (fun u => |det Dτ_g(u)|)`.
   It is a theorem for analytic isomorphisms. It is not in Mathlib v4.19.0, and here it is proved only for Möbius maps.
2. **Charts.** `HomLmjFrames` uses one chart of full measure. An orbit U(K_v) without such a chart needs a partition.
3. **The manuscript's metric.** The metric on −K_X over an integral model, and its restriction to the orbit, are not constructed.
4. **The adelic law.** `HomRhdMetric (act z) (c z) ν` for the restricted product, with convergence factors, needs the product of the local densities. At almost all places x is integral and preserves the metric. This is not treated.

Nothing here concerns `HomRhdNormalized`, the constant from the convergence factors, τ(G_z) or Proposition 13.1.

## Checks

- Lean 4.19.0, directly on the module and its compiled imports: `lake env lean -j1 Manin/HomLocalMetricJacobian.lean`. No errors or warnings.
- `#print axioms` on all named declarations: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide`.
- A separate agent, which did not write the proofs, derived the law and the SL₂ formulas from the TeX before reading the Lean file, compared the statements, repeated the Lean check, and applied the law at ℝ, ℂ and ℚ_p. It found no error in a statement or proof. Its corrections to the comments and to this report are included.
- A full `lake build` and `check.py` were not run. The file adds global measurable structures on SL₂(K) and on the projective line of K²; the integrator should watch for conflicts with other modules.
