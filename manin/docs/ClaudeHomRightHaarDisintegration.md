# The right Haar disintegration (13.5) and its mass factor

Issue: [rtakloo/formalization#41](https://github.com/rtakloo/formalization/issues/41). Lean file: [HomRightHaarDisintegration.lean](../Manin/HomRightHaarDisintegration.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. Base: `3128318`.

**Is `HomUnfoldingData.haar` discharged for the adelic groups? No.** The field is derived from more elementary data (`HomRhdData`), and it is proved without any remaining hypothesis for one real group. For the groups G(𝔸) and G_z(𝔸) of the manuscript the elementary data are not constructed. What is missing is named below, with its type.

In particular, `HomRhdMetric` assumes the metric-measure Jacobian law that supplies the exponential density, and `HomRhdNormalized` assumes agreement on one set that fixes the local and convergence-factor constant. Neither has been proved for the manuscript's adelic groups. The model mass 2 is not an identification with τ(G_z).

| Status | Content |
|---|---|
| Proved in Lean, no hypothesis left | The model: `homRhdModelUnfolding`, and the theorems with prefix `hom_rhd_model_` and `hom_rhd_sol_` |
| Proved in Lean, general | The mass formula `hom_rhd_quotient_mass`; right invariance of d_r h, `hom_rhd_stabilizer_right` |
| Conditional reduction, assuming the law of the metric measure in terms of a section, and that c(hg) − c(g) does not depend on g (both follow from `HomRhdMetric`) | `hom_rhd_right_invariant`, `hom_rhd_density`, `hom_rhd_constant` |
| Conditional reduction, assuming `HomRhdData` | `hom_rhd_haar`, `hom_rhd_mass_pos`, `homRhdUnfolding`: the field `haar`, and the positive mass |
| Open application | `HomRhdData` for G(𝔸): mainly the fields `metric` and `normalized`. The number-field instance was not built |

## The claim

Equation (13.5), TeX 4028–4035, is dg = e^{h_z(g)} dν(y) d_r h, with h_z = κ∘λ_z. Step 4 (TeX 4036–4048) splits d_r h into the character variable and the kernel, where the fibers have mass τ(G_z). In `HomUnfoldingData` the two steps are one identity of measures on a fundamental domain, in the coordinates g = h̄ d(ℓ) σ_z(y), with h̄ in the quotient [G_z]¹ of mass one and τ(G_z) outside.

The manuscript acts on the right, so the stabilizer is on the left of the coordinates, and its Haar measure is a right Haar measure.

## The proof

Write K for the kernel of Log_z, Λ for the rational stabilizer as a subgroup of K, and μ for a right Haar measure on K.

1. **The stabilizer** (`hom_rhd_stabilizer_right`). In the coordinates h = k d(a) the measure da dμ(k) is right invariant. Right translation by h₀ sends (k, a) to (k · c(a), a + L(h₀)) with c(a) ∈ K, and μ absorbs c(a). The other order d(a) k gives a left Haar measure in general.
2. **The metric measure** (`HomRhdMetric`). Right translation by x maps the orbit to itself, and the image of ν has density exp(c(g) − c(g x⁻¹)) with respect to ν. This depends only on the point z·g, since c(hg) − c(g) does not depend on g. The law itself implies this (`hom_rhd_metric_shift`: take x = g′⁻¹g). This is the change of variables for a metric measure. In detail: let dν = ‖∂_u‖ du in a coordinate u, and e_z·g = s ∂_u at the point z·g. Then e_z·g x⁻¹ = s (dy/du) ∂_y at y = u·x⁻¹, so the density of the image of ν is ‖e_z·g x⁻¹‖ / ‖e_z·g‖, which is exp(h_z(g) − h_z(g x⁻¹)), since h_z = −log ‖e_z·g‖ (TeX 4005–4007). This computation is on paper, for a local field. It is not in the Lean file.
3. **Right invariance of e^c dν d_r h** (`hom_rhd_right_invariant`). Write h σ(y) x = h β(y) σ(y·x) with β(y) in the stabilizer. By step 2 the image of dν d_r h under right translation has the density exp(c(g) − c(g x⁻¹)), and d_r h absorbs β(y). The factor e^{c(g)} becomes e^{c(g x⁻¹)}. The product is again e^{c(g)}.
4. **Uniqueness** (`hom_rhd_density`, `hom_rhd_constant`). Both sides of (13.5) are σ-finite and right invariant, so they agree up to one constant. If they agree on one set of finite positive measure, the constant is 1.
5. **The mass** (`hom_rhd_quotient_mass`). Let s be the section of q: K → Λ\K and π the right invariant probability measure. The sum over γ ∈ Λ of the images of π under x ↦ γ s(x) is right invariant on K, and gives s(Q) the mass 1. So μ is μ(s(Q)) times this measure. Restriction to s(Q) gives μ|_{s(Q)} = μ(s(Q)) · s_*π. Finiteness of the mass, and positivity for μ ≠ 0, are conclusions. In `HomRhdData`, μ ≠ 0 follows from `normalized` (`hom_rhd_kernel_ne`), so the mass is positive (`hom_rhd_mass_pos`), as `hom_unfold_orbit` requires.
6. **The field** (`hom_rhd_restrict`, `hom_rhd_domain`, `hom_rhd_haar`). The set of all h̄ d(ℓ) σ(y) with h̄ ∈ s(Q) is a fundamental domain for G_z(F). Restrict step 4 to it and use step 5.

Step 5 is the only place where the mass enters. There is no second normalization, so no τ² can arise, and τ⁻¹ would stand on the other side of the identity. `hom_rhd_mass_unique` says that on a set of positive measure the identity holds for at most one value of the mass.

**Signs.** The exponent is +κ(λ_z(g)) with right Haar measure d_r h. By (13.2), TeX 3932, c(hg) = c(g) − κ(0, Log_z h). In the model κ(y, a) = y − a, so c(hg) = c(g) + L(h), and left translation by d(t) multiplies the image of d_r h by exp(t) (`hom_rhd_stab_modulus`). This agrees with the SL₂ example of TeX 4050–4064: there left translation by diag(c, c⁻¹) sends E to a set with |c|² times the measure, so the image measure has the factor |c|⁻², and e^{h_z} changes by |c|⁻² as well.

## Main declarations

| Declaration | Statement |
|---|---|
| `homRhdStab`, `hom_rhd_stabilizer_right` | d_r h as the image of da dμ(k) under k d(a), and its right invariance |
| `homRhdMeasure` | The right side of (13.5) |
| `HomRhdMetric` | The transformation law of ν under right translation. It does not mention the stabilizer, a section or dg, but it implies a constraint on the stabilizer |
| `hom_rhd_metric_shift` | The constraint: c(hg) − c(g) does not depend on g |
| `HomRhdNormalized` | Two measures agree on one set of finite positive measure |
| `hom_rhd_right_invariant` | The right side of (13.5) is right invariant on G |
| `hom_rhd_density` | **(13.5)** from right invariance of dg, `HomRhdMetric` and `HomRhdNormalized` |
| `hom_rhd_constant` | Without `HomRhdNormalized`, (13.5) up to one constant in (0, ∞) |
| `hom_rhd_quotient_mass` | The mass occurs once; it is finite, and positive if μ ≠ 0 |
| `hom_rhd_mass_unique` | At most one value of the mass is possible |
| `hom_rhd_domain` | The fundamental domain |
| `HomRhdData` | The elementary data for each orbit |
| `hom_rhd_haar` | **The field `haar`**, the fundamental domain, and the mass as μ(s(Q)), finite and positive |
| `hom_rhd_mass_pos` | The mass is positive |
| `homRhdUnfolding` | `HomUnfoldingData` from `HomRhdData` |
| `homRhdModelUnfolding` | **An inhabitant of `HomUnfoldingData`** |
| `hom_rhd_model_mass_forced`, `hom_rhd_model_sign`, `hom_rhd_model_sign_full`, `hom_rhd_model_order` | In the model, on the given fundamental domain, the mass 2, the sign and the order of the factors cannot be changed |
| `hom_rhd_model_unfold` | Proposition 13.1 in the model, for integrable tests, from `hom_unfold_orbit` |

## Statement to source

| Source | Lean |
|---|---|
| Step 1, sections (TeX 3995–4001) | Fields `σ`, `lift`, `measurable_σ` of `HomRhdData`. Assumed |
| Step 2, the vertical block gives right Haar measure on G_z (TeX 4003–4023) | `hom_rhd_right_invariant` and `hom_rhd_density`. The Lean proof uses uniqueness of Haar measure in place of the differential form |
| Step 2, the horizontal block (same lines) | The field `metric`. Assumed in general, proved in the model |
| Step 3, convergence factors and the constant 1 in (13.5) (TeX 4024–4035) | The field `normalized`. Assumed in general, proved in the model |
| Step 4, translates of Haar measure on the kernel, each of mass τ (TeX 4036–4040) | `hom_rhd_stabilizer_right`, `hom_rhd_quotient_mass` |
| Step 4, the modular character is trivial on the kernel (TeX 4037–4038) | Not needed. μ is only assumed right invariant |
| Step 4, substitution a = a_z(σ_z(y)) − Log_z(h) (TeX 4041–4048) | Not here. It is in `hom_apply_integral`, used by `hom_unfold_orbit` |
| The sign in (13.5) (TeX 4050–4064) | `hom_rhd_stab_modulus`, `hom_rhd_model_sign`, `hom_rhd_model_sign_full`, for another group |
| (13.3), d h̄ has mass one (TeX 3955–3971) | `HomPeriodModel.probability` |

## Hypotheses that remain

`hom_rhd_haar` takes `D : HomPeriodModel` and `R : HomRhdData`. It also needs σ-finite ν, da and dg, da and dg right invariant, countable Γ_z, measurable group operations on G and G_z(𝔸), and measurable points in G_z(𝔸) (`MeasurableSingletonClass (Hz z)`). The space Z of the character coordinates is a real normed space with its Borel σ-algebra (`BorelSpace Z`). The proof uses only that it is a normed group.

| Hypothesis | Meaning | Status |
|---|---|---|
| `D : HomPeriodModel` | The quotient [G_z]¹, its section and its normalized measure, the fibers, the shift (13.2) | open, `hom-period-model` |
| `σ`, `d`, `lift`, `log`, `measurable_*` | Measurable sections of the orbit map and of Log_z; measurable orbit map, orbit, logarithm, quotient map and exponent | open for the adelic groups. Standard for closed subgroups of second countable locally compact groups, not proved here |
| `embedding` | G_z(𝔸) is measurably embedded in G(𝔸) | open; follows from a closed embedding |
| `μ`, `sigmaFinite`, `right_invariant` | A right Haar measure on ker Log_z | open; existence is in Mathlib once the topology is set up. Its normalization is part of `normalized` |
| `rational`, `quotient` | G_z(F) lies in the kernel, by the product formula; Q is the quotient of the kernel by it | open |
| `metric` | `HomRhdMetric (act z) (c z) ν` | **open**, the analytic content of Step 2 |
| `normalized` | `HomRhdNormalized dg (homRhdMeasure …)` | **open**, the content of Step 3 |
| dg right invariant | G(𝔸) is unimodular, or dg is defined with right invariant forms | open, standard |

`normalized` compares dg with the right side of (13.5) on one set only. No field states a mass, a fundamental domain, or an identity of measures on G. Without `metric`, `normalized` does not give (13.5).

There is no field for the dependence of c(hg) − c(g) on g, since `metric` and the fibers imply it. For c = κ∘λ_z it is also proved directly from (13.2), in `hom_rhd_shift`. That theorem is a check on the exponent and is not used in the derivation.

## What is missing for restricted products

Apart from the sections, the measurability and the period model listed above, two statements remain for the field `haar`, for each orbit z. A third is needed for Proposition 13.1 and (13.6). In the notation of the Lean file:

```lean
-- (a) the metric measure of (2.3) on the adelic orbit, with c z g = κ (λ_z(g))
HomRhdMetric (act z) (c z) ν
-- (b) the Tamagawa measures fit together on one set
HomRhdNormalized dg (homRhdMeasure (D.ι z) (R.σ z) (D.L z) (R.d z)
  (ν.comap ((↑) : range (act z) → Y)) da (R.μ z) (c z))
-- (c) the mass is the Tamagawa number, where τ z stands for τ(G_z)
R.mass z = τ z
```

(a) For x in G(𝔸) this is a product over v of the local change of variables in step 2 above. At almost all v the component of x is integral and preserves the metric and the measure. The missing theorem says that a restricted product measure, with convergence factors, transforms by the product of the local densities. The convergence factors do not change under translation, so they do not occur in (a).

(b) By `hom_rhd_constant`, (a) gives (13.5) up to one constant. The constant is the minimal remaining premise. It can be computed on one set S = ∏ S_v. This needs (13.5) at each place for the measures |ω_G|, |ω_{G_z}| and ‖ω_U‖, with integral sections at almost all places; the cancellation of the convergence factors λ_v(P_U) and of the constant ρ_{P_U} of (2.3), TeX 1203–1210; the product formula for the rational scalar; and da dual to the lattice of rational characters. Mathlib v4.19.0 has the restricted product as a topological space (`Mathlib.Topology.Algebra.RestrictedProduct`). I found no Haar measure on it, with or without convergence factors.

(c) With dg, ν and da fixed, (b) does fix μ, because (13.5) then allows only one multiple of it. What is missing is that this μ is the Tamagawa measure on the kernel for the same da. Then μ(s(Q)) is τ(G_z) by definition. The measure ν must be the one of the manuscript: in the model, a reviewer replaced ν by ν/3 and μ by 3μ, and proved that dg does not change and that the mass becomes 6.

## The instance

G is ℝ³ with coordinates (y, r, b) and

(y, r, b)(y', r', b') = (e^{−r'} y + y', r + r', e^{r'} b + b').

This is ℝ ⋉ ℝ², a locally compact group. It is not commutative (`hom_rhd_sol_noncomm`), and dy dr db is a left and right Haar measure, so it is unimodular.

- The orbit map is g ↦ y, on which G acts by y ↦ e^{−r'} y + y'. The orbit is ℝ, with ν = e^{−y} dy.
- The stabilizer is y = 0, the ax + b group. Its right Haar measure is not left invariant (`hom_rhd_stab_not_left`).
- Log is r, the character coordinate is a = −r, and κ(y, a) = y − a. So the exponent is y + r, which varies on the orbit and on the stabilizer.
- The kernel is the line of b, with μ = db. The rational stabilizer is b ∈ 2ℤ, and the quotient is a circle with its measure of mass one. So τ = 2 (`hom_rhd_model_mass`).
- The fundamental domain is 0 < e^{−r} b ≤ 2 (`hom_rhd_model_domain`). On it the identity reads dy dr db = e^{y+r} · 2 · e^{−y} dy da dh̄ with b = e^r · 2h̄.

`HomRhdMetric` is proved by the substitution u = e^{−r'} y + y'. `HomRhdNormalized` is proved on the unit cube. For this the right side of (13.5) is computed by Tonelli and a linear substitution (`hom_rhd_sol_density`). That computation gives (13.5) in the model directly, so the model confirms the general theorem by a second route, and does not depend on it for its truth.

Tests of the formula in the model:

- `hom_rhd_model_mass_forced`: if the identity holds with the mass T, then T = 2. So it fails with 2⁻¹ and with 2² = 4.
- `hom_rhd_model_sign`: with the mass 2 it fails for κ(y, a) = y + a. Here only the stabilizer part of κ is reversed.
- `hom_rhd_model_sign_full`: with the mass 2 it fails for exp(−κ∘λ), where the whole exponent is reversed.
- `hom_rhd_model_order`: with d(ℓ) h̄ σ(y) in place of h̄ d(ℓ) σ(y) it fails on the same fundamental domain, for every mass and every exponent. The reason is the support: d(ℓ) h̄ σ(y) has 0 < b ≤ 2, and this misses a part of the domain 0 < e^{−r} b ≤ 2. Without the quotient, on the whole group, the swapped order d(ℓ) k σ(y) does satisfy an identity, with the exponent y in place of y + r. So what is lost is the modulus e^r. This last computation is on paper.

## Relation to earlier work

The branch `manin/2612-37749-claude-hom-audit` at `ecd3421` has reviewed files `HomHaar*.lean`, in which (13.5) is a hypothesis. They are not on this branch and are not imported. The following were ported with new names: the kernel coordinates and the right invariance on the stabilizer (`HomHaarKernel`), a scalar on a product measure and a set of finite positive measure (`HomHaarUnique`). The orbit coordinates follow `HomHaarOrbit`, with a measurable embedding in place of standard Borel spaces. New here: (13.5) from the law of ν, the mass theorem, the field `haar`, and the model with a unimodular group and mass 2.

## Limits

1. The number-field instance was not built. Propositions 13.1 and 15.1 are not proved unconditionally.
2. The kernel in the model is commutative. The general theorem distinguishes Λ\K from K/Λ, but the model does not test this.
3. The model has one orbit and is real, not adelic. It is an instance of `HomUnfoldingData` and of `hom_unfold_orbit`, not of `hom_smoothed_identity`.
4. The fundamental domain is the one given by the section of [G_z]¹. For another fundamental domain the coordinates change.
5. That ν exists is not proved in general. If dg is also left invariant, the law of ν forces the modular character of the stabilizer. This is not proved here.
6. The rational group of the model is not a lattice in G: it is contained in r = 0. So the quotient of G by it has infinite volume. This does not affect (13.5), which concerns one orbit.
7. The mass does not depend on the section s, though the definition uses s(Q). Another section is s′(x) = γ(x) s(x) with γ(x) ∈ Λ, so the sum over Λ in step 5 is the same measure for s and s′, and the two masses are equal. This argument is not in the Lean file.

## Proposed integration (not made)

```lean
import Manin.HomRightHaarDisintegration
```

Register rows (id, kind, status, source, lean, requires, description; tab separated).

```
hom-rhd-metric	data	open	§13 Step 2	Manin.HomRhdMetric	-	Transformation law of the metric measure on each adelic orbit under right translation
hom-rhd-normalized	data	open	§13 Step 3	Manin.HomRhdNormalized	hom-measure-normalization	The measure of the group and the right side of (13.5) agree on one set of finite positive measure
hom-rhd-data	data	open	(13.5)	Manin.HomRhdData	hom-period-model,hom-rhd-metric,hom-rhd-normalized	Sections, kernel measure, law of the metric measure and one normalization for each orbit
hom-rhd-stabilizer	lemma	checked	§13 Step 4	Manin.hom_rhd_stabilizer_right	-	Right Haar measure of the stabilizer in the order kernel times section
hom-rhd-mass	lemma	checked	§13 Step 4	Manin.hom_rhd_quotient_mass	-	Haar measure on representatives is the mass times the normalized quotient measure
hom-rhd-unique	lemma	checked	(13.5)	Manin.hom_rhd_mass_unique	-	At most one value of the mass is possible
hom-rhd-invariant	reduction	checked	(13.5)	Manin.hom_rhd_right_invariant	hom-rhd-metric	The right side of (13.5) is right invariant on the group
hom-rhd-density	reduction	checked	(13.5)	Manin.hom_rhd_density	hom-rhd-metric,hom-rhd-normalized,hom-rhd-invariant,hom-rhd-stabilizer	Density identity from the law of the metric measure and one set
hom-rhd-haar	reduction	checked	(13.5)	Manin.hom_rhd_haar	hom-rhd-data,hom-rhd-density,hom-rhd-mass	The field haar of the unfolding data with its fundamental domain and positive mass
hom-rhd-instance	lemma	checked	(13.5)	Manin.hom_rhd_model_mass_forced	hom-rhd-unique	In the unconditional model, with a unimodular group and a nonunimodular stabilizer, only the mass two is possible
```

`hom-rhd-instance` is unconditional, so it requires no open row, directly or through another row. Its proof does apply the theorem `hom_rhd_haar`, but every hypothesis of that theorem is proved for the model in `homRhdModelData`.

`hom-right-haar-data` and `hom-unfold-data` stay `open`. The id `hom-unfolding-data`, for `HomUnfoldingData`, is only proposed and is not in the register. If it is added, it stays `open` and may require `hom-rhd-haar`. Statement (c) above also stays open. It belongs to `hom-measure-normalization`.

The file has 73 public theorems. `check.py` requires a row for each of them. The rows above cover 7, so 66 still need rows.

## Checks

Lean 4.19.0 and Mathlib v4.19.0, base `3128318`, in a detached checkout. From `manin/`, with `LEAN_PATH` set to the compiled packages and the compiled project files of `manin/2612-37749-claude-hom-formalize`:

```
lean -j1 Manin/HomRightHaarDisintegration.lean
```

On the final file, after the corrections from the review: exit code 0, no warnings, 62 s real (14 s user). The file imports only `Manin.HomSmoothedUnfolding`, `Mathlib.Algebra.Group.MinimalAxioms` and `Mathlib.MeasureTheory.Group.Prod`.

The same command on a copy followed by `#print axioms` for all 109 named theorems, definitions and structures, including the 73 public theorems, gave exit code 0. Each depends at most on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`.

`lake build`, `check.py` and `Audit.lean` were **not** run, since the module is not imported or registered.

## Review

Two separate agents reviewed the first version. Neither wrote proofs for it before the review. The same lead session directed the author and both reviewers.

- **Mathematical review: pass with notes.** The reviewer derived the orientation, the sign, the order of the factors, the modulus and the mass on paper before opening the files, and then checked the model by hand and every TeX line cited. The reviewer did not run Lean.
- **Lean review: pass with notes.** The reviewer repeated the check and the axiom report (exit code 0), examined junk values and instance hypotheses, and compiled 14 declarations of their own. Among them: the masses 1/2, 4 and −1 fail in the model, and a concrete integral over the fundamental domain has the value computed by hand. The expected statements of this review were not written blind.

The notes were corrected afterwards. The corrected version was checked with Lean as stated above. The Lean reviewer then compared the corrected version with the first one, repeated the Lean check and the axiom report (exit code 0), and confirmed it. The proofs of `hom_rhd_metric_shift` and `hom_rhd_kernel_ne` come from that reviewer, so their review is not independent. The mathematical reviewer did not see the corrected version.

Added or changed after the review:

- New theorems `hom_rhd_metric_shift`, `hom_rhd_kernel_ne`, `hom_rhd_mass_pos`, `hom_rhd_model_exponent` and `hom_rhd_model_sign_full`. The proofs of the first two are those of the Lean reviewer, with small changes. The positivity of the mass and the reversed sign were also first proved by that reviewer.
- `hom_rhd_haar` has the positive mass as a further conclusion.
- The field `shift` of `HomRhdData` was removed. It is now derived.
- `hom_rhd_model_sign` has the same statement. Its proof is now a case of `hom_rhd_model_exponent`.
- Docstrings, and this document.

Not reviewed: a full build. The adelic facts about sections and finite covolume were judged from standard theory, not from a proof.
