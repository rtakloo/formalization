# The mass τ(T) = 1 of the split torus over a number field

Issue: [rtakloo/formalization#82](https://github.com/rtakloo/formalization/issues/82). Lean file: [HomQuadricTamagawaMass.lean](../Manin/HomQuadricTamagawaMass.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), TeX 1159–1211 and 4020–4148. TeX lines refer to `Manin-tori.tex`. Base: `767b000`. It continues [the measures of #51](ClaudeHomQuadricHaarNormalization.md) and [the orbit identity of #60](ClaudeHomQuadricBrauerOrbit.md).

**Is τ(T) = 1 proved? Yes, for T = 𝔾_m over every number field F, with no hypothesis.** The normalization is the one of §13 and #51. The residue of ζ_F is also proved here, so no literature input is left in this statement. Nothing is claimed for nonsplit tori, for other orbits, or for Proposition 13.1.

| Status | Content |
|---|---|
| Proved | `hom_qtm_domain_unique`, `hom_qtm_fundamental`: an explicit measurable set of representatives for F* in 𝔸ˣ and in 𝔸¹ |
| Proved | `hom_qtm_covolume`: for every ρ ≠ 0 and every measurable fundamental domain D, μ(D) = ρ⁻¹ · 2^{r₁}(2π)^{r₂} h R / (w \|d_F\|^{1/2}) |
| Proved | `hom_qtm_residue`: lim (s − 1)ζ_F(s) = 2^{r₁}(2π)^{r₂} h R / (w \|d_F\|^{1/2}), so `HomQhnResidue` holds for every F |
| Proved | `hom_qtm_mass_one`, `hom_qtm_number_field`: τ(T) = 1 for every F. `hom_qtm_rational`: the case F = ℚ, with ρ = 1 |
| Proved | `homQtmQuotient`, `hom_qtm_disintegration`: the quotient data `HomQhnQuotient` of #51 exist, and its mass formula holds with τ = 1 |
| Proved | `hom_qtm_orbit_identity`: `hom_qbo_number_field` of #60 with the actual mass as weight |
| Proved | `hom_qtm_different_discr`: N(𝔡_F) = \|d_F\| |
| Open | Nonsplit tori, other orbits Ω_z, vol([SL₂]) = 1, the period model and Proposition 13.1 |

## The mass

| Object | Lean | Definition |
|---|---|---|
| T(𝔸) | `homQhnIdeles` (#51) | the ideles |
| T(𝔸)¹ | `(homQhnLog _).ker` (#51) | the kernel of Log t = ∑_v log \|t_v\| |
| T(F) in T(𝔸)¹ | `homQtmRational` | the image of F*. By `hom_qtm_rational_stab` it is the group `homQohStab` of #51 and #60 |
| θ | `HomQhnTorusHaar` (#51) | ρ⁻¹ ∏_v λ_v \|t\|⁻¹ dt |
| μ | `homQhnKernel` (#51) | the measure on T(𝔸)¹ with da × μ = θ, da Lebesgue measure on ℝ |
| τ | μ(D) | D any fundamental domain for T(F), in the sense of `IsFundamentalDomain` of Mathlib |

ρ is the residue (`HomQhnResidue`). It is determined by F (`hom_qhn_residue_unique`). θ is determined by ρ (`hom_qhn_specified`). μ is given by θ and a section d of Log. `hom_qtm_mass_one` holds for every measurable homomorphic section d and every D. So τ does not depend on d or D.

## Normalization

Every constant is the one in the definitions of #51. None is chosen here.

- **Complex places.** dx_v is twice planar Lebesgue measure. This gives the factor 2^{r₂} (`hom_qtm_arch_map`). |t| is |z|², so Log contains 2 log |z|, and |t| is the norm of ℝ^{r₁} × ℂ^{r₂} in Mathlib (`hom_qtm_arch_norm`).
- **Finite places.** λ_v vol(𝒪_vˣ) = N(𝔡_v)^{-1/2}. The product is |d_F|^{-1/2} (`hom_qtm_tail_value`). λ_v = 1 at the infinite places.
- **da.** The coordinate is a = Log, as in TeX 4037–4047. No factor [F : ℚ] occurs.
- **ρ.** θ contains ρ⁻¹. So τ = 1 is equivalent to the value of ρ.

The torus is commutative, so left and right measures agree. T(F) acts on the left, as in the quotient T(F)\T(𝔸)¹. The embedding t ↦ diag(t, t⁻¹) and the right action M·g = g⁻¹Mg are those of #51 and #60.

## The proof

1. **Representatives.** Each idele has a fractional ideal. Multiply by c ∈ F* to reach a chosen integral ideal J_C in its class C. A unit of 𝒪_F moves the infinite part to the fundamental cone of Mathlib. This cone is stable under the roots of unity. We take the points for which the argument of one coordinate is least under them. The result has exactly one point in each orbit, not only almost everywhere.
2. **From μ to θ.** μ(D) = ∫ |t| dθ over the representatives with |t| ≤ 1, since ∫_{a ≤ 0} e^a da = 1.
3. **One class.** Translation by an idele with ideal J_C reduces each class to the units at the finite places. The measure |t| d^×t is dt at the infinite places. Each class gives the same value ρ⁻¹ |d_F|^{-1/2} 2^{r₂} V/w, where V is the volume of the points of norm ≤ 1 in the cone. There are h classes.
4. **V.** V = 2^{r₁} π^{r₂} R is `volume_normLeOne` of Mathlib.
5. **The residue.** In each class the ideals of norm ≤ x number κ₀x + o(x) (`hom_qtm_class_tendsto`). This uses the lattice point theorem, the covolume of an ideal and the cone in Mathlib. Summing over the classes and using the Abelian theorem `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg` gives the limit for the ideal series. The Euler product is `hom_qhn_hasSum_euler` of `HomQhnResidueFromVoight`.

So 5 removes the input `UnitaryVoight` from the residue of #51, for the real limit s → 1⁺. It does not prove `UnitaryVoight`, which also asserts an analytic extension to Re(s) > 0.

## The orbit identity of #60

There is one rational orbit, the orbit of z₀, with stabilizer T. `hom_qtm_orbit_identity` takes τ(z₀) = μ(D). In Lean, τ is the constant function on U(F)/SL₂(F) with the value μ(D). It is not defined as the Tamagawa measure of the stabilizer of each rational point. This suffices because there is one orbit. The hypothesis τ(T) = 1 of `hom_qbo_number_field` is then a theorem. The comparison of Pic(T) with Br(U)/Br(F) (`HomQboComparison`) is a different premise and is not used or proved here.

## Remaining premises

None for the theorems in this file. `hom_qtm_mass_one`, `hom_qtm_disintegration` and `hom_qtm_orbit_identity` take ρ, θ and d with their defining properties as arguments. `hom_qtm_covolume` takes θ and d, with any ρ ≠ 0. `hom_qtm_rational` takes θ and d, with ρ = 1. `hom_qtm_disintegration` also takes ν and dg. These exist by `hom_qtm_residue`, `hom_qhn_specified` and `hom_qhn_scaling`, and `hom_qtm_number_field` states the existence.

That `homQhnDual` is self-dual for the character of TeX 1159–1160 is the statement of the manuscript, as in #51. Only its values are used.

As in #51, P_U = ℤ with trivial Galois action, and so L(s, P_U) = ζ_F(s), is on paper. `homQhnFactor` and `HomQhnResidue` are written for that lattice.

**Literature.** No external theorem is assumed. The class number formula is usually quoted from Neukirch, Algebraic Number Theory, VII, Corollary 5.11. That book was not consulted, and the corollary number comes from the report of #51.

## Limits

- T is the split torus 𝔾_m. Lemma 13.3 and the mass formula (TeX 4118–4124) for other stabilizers are not treated.
- μ is right invariant and σ-finite. Regularity is not stated.
- The topology of T(F)\T(𝔸)¹ is not used. Compactness is not stated. Finite mass is proved.

## Proposed register and import lines

For the bootstrap integrator; no shared file was changed.

- `import Manin.HomQuadricTamagawaMass` in `Manin.lean`.
- `hom_qtm_covolume`, `hom_qtm_residue`, `hom_qtm_mass_one`, `hom_qtm_number_field`, `hom_qtm_rational`, `hom_qtm_disintegration`, `hom_qtm_orbit_identity`, `hom_qtm_different_discr`: checked, no premise. Prerequisites: `hom_qhn_specified`, `hom_qhn_scaling`, `hom_qhn_right_haar`, `hom_qhn_kernel_lintegral`, `hom_qhn_hasSum_euler`, `hom_qhn_mass`, `hom_qbo_number_field`.
- `HomQhnResidue` for F ≠ ℚ and `HomQhnQuotient`, listed as reference and open by #51: now checked.
- τ(T) = 1, listed as open by #51 and as a premise by #60: now checked for T = 𝔾_m.

## Checks

- Lean 4.19.0, in `manin/`: `lake env lean -j1 Manin/HomQuadricTamagawaMass.lean`, with `-o` and `-i` to a scratch folder. Exit code 0, no errors or warnings.
- Lean's axiom collector (`CollectAxioms`, used by `#print axioms`) in a scratch file, on all 114 named declarations, and `#print axioms` on `hom_qtm_mass_one`, `hom_qtm_orbit_identity` and `hom_qtm_disintegration`: only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in the file.
- The imported module `Manin.HomQhnResidueFromVoight` was not in the prebuilt set. It was built with `lake build Manin.HomQhnResidueFromVoight`.
- The file was checked at bootstrap `767b000`. It imports `Manin.HomQhnResidueFromVoight`, which is in the bootstrap branch and not in the Claude branch, so it does not compile on the Claude branch alone.
- Review: a separate agent, which did not write the proofs, fixed its expected statement and the constants from the TeX and #51 first. It compared types and definitions, repeated the Lean check and the axiom list, and tested F = ℚ. Verdict: pass with corrections, all in wording or whitespace. They are included, and the Lean check was repeated after them.
- Not run: a full `lake build` and `check.py`.
- The file adds four global instances: `homQtmFieldCountable` (Fˣ is countable), `homQtmGlobalCountable`, `homQtmRationalCountable` and `homQtmUnitsSigma`.
- Names: the prefix is `hom_qtm_` for theorems and `homQtm` for definitions.
