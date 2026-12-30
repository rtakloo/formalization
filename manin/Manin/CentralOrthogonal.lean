import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Lemma 5.1 for nilpotence step greater than one. Central phases
separate translates of an invariant vector in distinct conductor cosets. -/

namespace Manin
open scoped InnerProductSpace

variable {G F E : Type*} [Group G] [Field F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (R : G →* (E ≃ₗᵢ[ℂ] E))
    {f : G → F} {O : AddSubgroup F} {θ : F → ℂ} {h : F → G} {Φ : E}

/-- The commutator identity gives a phase relation on the translate, so
invariance of the original vector forces its matrix coefficient to vanish. -/
theorem central_coefficient_zero
    (hfix : ∀ t ∈ O, R (h t) Φ = Φ)
    (hphase : ∀ g t, t ∈ O →
      R (g * h t * g⁻¹ * (h t)⁻¹) (R (h t) (R g Φ)) =
        θ (t * f g) • R (h t) (R g Φ))
    (hcond : ∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1)
    {g : G} (hne : f g ∉ O) : ⟪R g Φ, Φ⟫_ℂ = 0 := by
  obtain ⟨t, ht, hθ⟩ := hcond (f g) hne
  have he : R g Φ = θ (t * f g) • R (h t) (R g Φ) := by
    rw [← hphase g t ht]
    have hid : (g * h t * g⁻¹ * (h t)⁻¹) * (h t * g) = g * h t := by
      rw [mul_assoc (g * h t * g⁻¹), inv_mul_cancel_left, inv_mul_cancel_right]
    have ha := congrArg (fun k => R k Φ) hid
    simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hfix t ht] using ha.symm
  have hi : ⟪Φ, R g Φ⟫_ℂ = θ (t * f g) * ⟪Φ, R g Φ⟫_ℂ := by
    calc
      _ = ⟪Φ, θ (t * f g) • R (h t) (R g Φ)⟫_ℂ := congrArg (fun z => ⟪Φ, z⟫_ℂ) he
      _ = θ (t * f g) * ⟪R (h t) Φ, R (h t) (R g Φ)⟫_ℂ := by
        rw [inner_smul_right, hfix t ht]
      _ = _ := by rw [LinearIsometryEquiv.inner_map_map]
  apply inner_eq_zero_symm.mpr
  by_contra hz
  exact hθ (mul_right_cancel₀ hz (hi.symm.trans (one_mul _).symm))

/-- The nonzero matrix coefficients are confined to one coset of O. -/
theorem central_orthogonal
    (hf : ∀ g g', f (g * g') = f g + f g')
    (hfix : ∀ t ∈ O, R (h t) Φ = Φ)
    (hphase : ∀ g t, t ∈ O →
      R (g * h t * g⁻¹ * (h t)⁻¹) (R (h t) (R g Φ)) =
        θ (t * f g) • R (h t) (R g Φ))
    (hcond : ∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1)
    {g g' : G} (hne : f g - f g' ∉ O) : ⟪R g Φ, R g' Φ⟫_ℂ = 0 := by
  have he : f ((g')⁻¹ * g) = f g - f g' := by
    rw [eq_sub_iff_add_eq, add_comm, ← hf, mul_inv_cancel_left]
  have hz := central_coefficient_zero R hfix hphase hcond (g := (g')⁻¹ * g) (he ▸ hne)
  rw [← (R g').inner_map_map] at hz
  have hi : R g' (R ((g')⁻¹ * g) Φ) = R g Φ := by
    simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] using
      congrArg (fun k => R k Φ) (mul_inv_cancel_left g' g)
  rwa [hi] at hz

/-- It suffices for the commutator and h(t)g to commute on Φ. In the paper
the commutator is central modulo the next term of the lower central series. -/
theorem central_orthogonal_of_commutation
    (hf : ∀ g g', f (g * g') = f g + f g')
    (hfix : ∀ t ∈ O, R (h t) Φ = Φ)
    (hphase : ∀ g t, t ∈ O → R (g * h t * g⁻¹ * (h t)⁻¹) Φ = θ (t * f g) • Φ)
    (hcomm : ∀ g t, t ∈ O →
      R (g * h t * g⁻¹ * (h t)⁻¹) (R (h t * g) Φ) =
        R (h t * g) (R (g * h t * g⁻¹ * (h t)⁻¹) Φ))
    (hcond : ∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1)
    {g g' : G} (hne : f g - f g' ∉ O) : ⟪R g Φ, R g' Φ⟫_ℂ = 0 := by
  refine central_orthogonal R hf hfix ?_ hcond hne
  intro k t ht
  have he := hcomm k t ht
  rw [hphase k t ht, map_smul] at he
  simpa only [map_mul R (h t) k, LinearIsometryEquiv.coe_mul, Function.comp_apply] using he

end Manin
