# The specified measure ν and equation (13.5) for T\SL₂ over a number field

Issue: [rtakloo/formalization#51](https://github.com/rtakloo/formalization/issues/51). Lean file: [HomQuadricHaarNormalization.lean](../Manin/HomQuadricHaarNormalization.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. Base: `2678c5c`. It continues [the metric law on restricted products](ClaudeHomRestrictedMetricJacobian.md).

**Is `HomRhdNormalized` discharged? For one family, yes:** U = T\SL₂ over every number field F, with the metric of 𝒪(2, 2), the measure ν = ρ ∏_v λ_v⁻¹ dω_{H,v} of TeX 1205–1211 and the self-dual measures of TeX 1159–1168. Equation (13.5) follows for this orbit. The residue ρ of ζ_F is a hypothesis for general F. For F = ℚ there is no hypothesis. Proposition 13.1 is not proved.

| Status | Content |
|---|---|
| Proved | `hom_qhn_local`: dg_v = exp(h_z) dν_v d^×t at one place, with constant one, over every local field |
| Proved | `hom_qhn_quadric_mass`, `hom_qhn_group_mass`, `hom_qhn_local_masses`: the local masses at a nonarchimedean place |
| Proved | `hom_qhn_exists`, `hom_qhn_unique`: restricted products of σ-finite measures with a convergent product of masses |
| Proved | `hom_qhn_specified`: the specified ν, θ and dg exist and are unique |
| Proved | `hom_qhn_compare`: ν = C·M for every measure M of #47 formed with the self-dual measures dx_v, for any admissible constants κ_v, with an explicit convergent product C ≠ 0 |
| Proved, for a given ρ ≠ 0 | `hom_qhn_right_haar`, `hom_qhn_normalized`, `hom_qhn_constant`: (13.5), `HomRhdNormalized` on an explicit set, and the uniqueness of the constant |
| Proved, from quotient data | `hom_qhn_mass`: the mass of T(F)\T(𝔸)¹ occurs once |
| Proved, from `HomQhnResidue` | `hom_qhn_number_field` |
| Proved, no hypothesis | `hom_qhn_residue_rat`, `hom_qhn_rational`: ρ = 1 for ℚ, and the theorem for F = ℚ |
| Open | The residue for F ≠ ℚ, τ(T) = 1, vol([SL₂]) = 1, the period model, Proposition 13.1, and the other orbits Ω_z |

## The measures

All are formed with the same dx_v (`homQhnDual`). `hom_qhn_dual_values` states its values: Lebesgue measure at a real place, twice planar Lebesgue measure at a complex place, and vol(𝒪_w) = N(𝔡_w)^{-1/2} at a finite place. Here 𝔡_w is the w-part of the different ideal of 𝒪_F over ℤ in Mathlib.

| Object | Lean | Definition |
|---|---|---|
| dω_{H,v} | `homRmjQuadric` (#47) | max(\|u\|, 1)⁻² max(\|w\|, 1)⁻² du dw |
| λ_v(P_U) | `homQhnFactor` | (1 − N(v)⁻¹)⁻¹ at a finite place, 1 at an infinite place |
| ρ_{P_U} | `HomQhnResidue` | lim (s − 1) ∏_w (1 − N(w)^{−s})⁻¹ as s decreases to 1, and ρ ≠ 0 |
| ν | `HomQhnNu` | ρ ∏_v λ_v⁻¹ dω_{H,v} |
| θ on T(𝔸) | `HomQhnTorusHaar` | ρ⁻¹ ∏_v λ_v \|t\|⁻¹ dt |
| dg on SL₂(𝔸) | `HomQhnTamagawa` | ∏_v \|da ∧ db ∧ dd / b\|_v, with no factors |
| μ on T(𝔸)¹ | `homQhnKernel` | from θ and Lebesgue measure da on ℝ; `hom_qhn_kernel` proves da × μ = θ |

P_U is the character lattice of the split torus T, so P_U = ℤ with trivial Galois action (TeX 4024–4034), and L(s, P_U) = ζ_F(s). This step is on paper: `homQhnFactor` and `HomQhnResidue` are written for that lattice. "Right Haar measure" in the names of declarations means right invariant and σ-finite. That dg ≠ 0, and that μ ≠ 0 in `hom_qhn_mass`, is proved. Regularity, and finiteness on compact sets, are not stated for the measures on SL₂(F_v), SL₂(𝔸), T(𝔸) and T(𝔸)¹.

No constant is free, and none is chosen to make an identity true.

## One place

In the coordinates b, a = ub, d = (b(u − w))⁻¹ the form da db dd/b becomes (u − w)⁻² du dw db/b. Since max |M_ij| = max(|u|, 1) max(|w|, 1)/|u − w|, this is exp(h_z) dν_v d^×t. The statement `hom_qhn_local` holds for every measurable section. It shows that dg_v is right invariant (`homQhnGroupInvariant`), from the law of #47.

At a nonarchimedean place let V = vol(𝒪) and let 𝔪 be the maximal ideal.

- For every u the points w with (u, w) integral have the mass V (`hom_qhn_fiber_mass`). So ν_v⁰(U(𝒪)) = V(V + vol(𝔪)) for ν_v⁰ = dω_{H,v}.
- vol(𝔪) = V/q (`hom_qhn_finite_residue`). So λ_v⁻¹ν_v⁰(U(𝒪)) = (1 − q⁻²)V², λ_v vol(𝒪ˣ) = V and vol(SL₂(𝒪)) = (1 − q⁻²)V³.
- The last is the product of the first two (`hom_qhn_group_mass`).

## The products

`HomQhnProduct S ν T₀ M` says that M is the restricted product of σ-finite measures ν_v: outside T₀ the masses ν_v(S_v) are finite, not zero, and have a convergent product, and for every finite T ⊇ T₀ the families integral outside T have the measure ∏_{v ∉ T} ν_v(S_v) · ∏_{v ∈ T} ν_v. Here T₀ is the set of infinite places. `HomRmjProduct` of #47 is the case of masses one and finite measures.

∏_w (1 − N(w)⁻²) converges and is not zero (`hom_qhn_euler`), and N(𝔡_w) = 1 at almost all w. So the three products converge. By contrast the masses of dω_{H,v} itself are (1 + 1/q)V², which is why #47 needed free constants.

`hom_qhn_compare`: if M is a measure of #47 with constants κ_v, then ν = C·M with C = ρ ∏_v λ_v⁻¹κ_v⁻¹. This product converges and C ≠ 0.

## The global identity

`hom_qhn_adelic` compares both sides of (13.5) at every stage T ⊇ T₀. There the exponent is a finite sum, the preimage of the integral families is a product of integral families, and the identity is the product of the local ones. Uniqueness of the restricted product gives the result. The factors λ_v⁻¹ and λ_v cancel at each place, and ρ and ρ⁻¹ cancel once.

- **The explicit set.** S (`homQhnTestSet`) contains the g with g_w ∈ SL₂(𝒪_w) at the finite places and ‖b − 1‖ ≤ 1/2, ‖a‖ ≤ 1, ‖d‖ ≤ 1 at the infinite places. `hom_qhn_test_volume`: dg(S) = ∏_{v infinite} dg_v(box) · ∏_w (1 − N(w)⁻²) N(𝔡_w)^{-3/2}, which is finite and not zero. `hom_qhn_normalized` is `HomRhdNormalized` on S.
- **Order of the proof.** Here the full identity dg = exp(h_z) dν d_r h is derived from the local identities, and the value on S is a consequence. The argument of `hom_rhd_density` (value on one set, invariance, metric law) is not needed for it. Its other inputs are also proved: `hom_qhn_invariant` and `hom_qhn_nu_metric`.
- **The constant.** `hom_qhn_constant`: with the same θ and dg the identity holds for aν only if a = 1. So, for this θ, a factor of ν that is not 1 cannot be omitted or counted twice. The identity does not determine ρ itself: ν contains ρ and θ contains ρ⁻¹, and (13.5) holds for every ρ ≠ 0 in this pair. The value of ρ matters for the mass τ.
- **The exponent** in `hom_qhn_number_field` is κ(λ(g)) of #47. `hom_qhn_log_shift` states that Log is the homomorphism in the shift (13.2) for the character coordinate of #46.

## The mass τ

`hom_qhn_mass`: let s(Q) be a measurable set of representatives for T(F)\T(𝔸)¹ and let Q have an invariant probability measure π (`HomQhnQuotient`). Put τ = μ(s(Q)). Then τ is finite and positive, and on the fundamental domain of the elements k d(a) σ(y), k ∈ s(Q),

dg = τ exp(h_z(g)) dπ da dν,

with one factor τ. That τ = 1, the Tamagawa number of 𝔾_m, is equivalent to the value of ρ in the class number formula. It is not proved, and not used.

The quotient data are not constructed in Lean, also not for ℚ. So `hom_qhn_mass` has a premise even for F = ℚ, and τ(T) = 1 is not proved there.

## Remaining premises

1. **The residue.** `HomQhnResidue F ρ` for F ≠ ℚ. This is the theorem of Dedekind and Hecke: ζ_F has a simple pole at 1 with positive residue. Source: Neukirch, Algebraic Number Theory, VII, Corollary 5.11. The book was not consulted. According to the reviewer, arXiv:2012.15669, Theorem 3.19, cites the same corollary for the simple pole. The integrator should confirm the corollary number. The project file `UnitaryVoight.lean` states the same input for the sum over ideals, from Voight, Quaternion Algebras, Theorem 26.2.3. The Euler product links the two; this link is on paper. A search of Mathlib v4.19.0 found no Dedekind zeta function. Only ρ ≠ 0 enters the proofs of (13.5); the limit identifies ρ with the constant of the manuscript.
2. **Quotient data.** `HomQhnQuotient`: compactness of the norm one idele classes and a measurable section. Only `hom_qhn_mass` uses it.
3. **Tamagawa.** That `homQhnDual` is self-dual for the character of TeX 1159–1160 is the statement of the manuscript, not proved. That dg gives SL₂(F)\SL₂(𝔸) the volume one (TeX 1239) is not proved or used.
4. **Proposition 13.1.** The period model `HomPeriodModel`, and so the data `HomRhdData`, are not constructed. The unfolding (13.4) is open for this orbit.
5. **Other orbits.** The file treats the single orbit T\SL₂. As in #47, −K_X = 2D is on paper, and the metric is that of 𝒪(2, 2) with maximum norms.

## Proposed register and import lines

For the bootstrap integrator; no shared file was changed.

- `import Manin.HomQuadricHaarNormalization` in `Manin.lean`.
- `hom_qhn_local`, `hom_qhn_local_masses`, `hom_qhn_exists`, `hom_qhn_unique`, `hom_qhn_specified`, `hom_qhn_compare`, `hom_qhn_residue_rat`, `hom_qhn_rational`: checked.
- `hom_qhn_number_field`: checked, with premise `HomQhnResidue`. Prerequisites: `hom_qhn_right_haar`, `hom_qhn_normalized`, `hom_qhn_invariant`, `hom_qhn_nu_metric`, `hom_qhn_scaling`, `hom_rmj_exponent`.
- `hom_qhn_mass`: checked, with premise `HomQhnQuotient`. Prerequisites: `hom_rhd_quotient_mass`, `hom_rhd_restrict`, `hom_rhd_domain`, `hom_qhn_rational_kernel`.
- `HomQhnResidue` for F ≠ ℚ: reference. `HomQhnQuotient`, τ(T) = 1 and Proposition 13.1 for T\SL₂: open.

## Checks

- Lean 4.19.0, in `manin/`, on the module and its compiled imports: `lake env lean -j1 Manin/HomQuadricHaarNormalization.lean`. Exit code 0, no errors or warnings.
- The same file was compiled again with `-o` and `-i`, to write its `.olean` and `.ilean`. Exit code 0, no errors or warnings. The axiom check below uses that file.
- `#print axioms` in a scratch file, on all 163 named declarations: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.
- Not run: a full `lake build` and `check.py`.
- Review: a separate agent that did not write the proofs fixed the expected statements from the TeX first, compared types, hypotheses and definitions, repeated the Lean check and the axiom list on all 163 declarations, and applied the results (F = ℚ; the place of ℚ of norm 2; ℝ). Verdict: pass with corrections. They are included, except one optional suggestion: `[ProperSpace K]` in `homQhnUnitsMul` is needed, since without it Lean does not find `MeasurableMul₂ K`. The checks above were repeated after the corrections.
- The file adds nine global instances: `homQhnUnitsMul`, `homQhnUnitsInv`, `homQhnTorusInvariant`, `homQhnTorusSigma`, `homQhnGroupSigma`, `homQhnGroupInvariant`, `homQhnDualHaar`, `homQhnFactorFinite` and `homQhnFactorSigma`. The first two concern `Kˣ` for a nontrivially normed field K; the integrator should watch for conflicts.
