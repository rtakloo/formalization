import Manin.CentralOrthogonal
import Manin.Contraction

/-! Lemma 5.1. The phase property is transported from the original
vector to each translate using conjugation in the central layer. -/

namespace Manin

open MeasureTheory
open scoped InnerProductSpace

variable {G F E : Type*} [Group G] [Field F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (R : G →* (E ≃ₗᵢ[ℂ] E))
    {f : G → F} {O : AddSubgroup F} {θ : F → ℂ} {h : F → G} {Φ : E}
    {Z : Set G} {c : G → F}

omit [Field F] in
theorem phase_on_translate
    (hphase : ∀ z ∈ Z, R z Φ = θ (c z) • Φ)
    (hconj : ∀ z ∈ Z, ∀ k, k⁻¹ * z * k ∈ Z ∧ c (k⁻¹ * z * k) = c z)
    {z : G} (hz : z ∈ Z) (k : G) :
    R z (R k Φ) = θ (c z) • R k Φ := by
  obtain ⟨h₁,h₂⟩ := hconj z hz k
  have he : R z (R k Φ) = R k (R (k⁻¹ * z * k) Φ) := by
    have hid : z * k = k * (k⁻¹ * z * k) := by rw [← mul_assoc k, mul_inv_cancel_left]
    simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] using
      congrArg (fun g => R g Φ) hid
  rw [he,hphase _ h₁,h₂,map_smul]

theorem phase_on_commutator
    (hphase : ∀ z ∈ Z, R z Φ = θ (c z) • Φ)
    (hconj : ∀ z ∈ Z, ∀ k, k⁻¹ * z * k ∈ Z ∧ c (k⁻¹ * z * k) = c z)
    (hcomm : ∀ g t, t ∈ O → g * h t * g⁻¹ * (h t)⁻¹ ∈ Z ∧
      c (g * h t * g⁻¹ * (h t)⁻¹) = t * f g)
    (g : G) (t : F) (ht : t ∈ O) :
    R (g * h t * g⁻¹ * (h t)⁻¹) (R (h t) (R g Φ)) =
      θ (t * f g) • R (h t) (R g Φ) := by
  obtain ⟨hz,hc⟩ := hcomm g t ht
  have he := phase_on_translate R hphase hconj hz (h t * g)
  simpa only [map_mul R (h t) g, LinearIsometryEquiv.coe_mul, Function.comp_apply,hc] using he

variable [MeasurableSpace G] [CompleteSpace E] {μ : Measure G} [IsProbabilityMeasure μ]

omit [Field F] [IsProbabilityMeasure μ] in
theorem norm_sq_of_first_character
    (hphase : ∀ g, R g Φ = θ (f g) • Φ) :
    ‖∫ g, R g Φ ∂μ‖ ^ 2 = ‖Φ‖ ^ 2 * ‖∫ g, θ (f g) ∂μ‖ ^ 2 :=
  norm_integral_sq_of_scalar_phase hphase

theorem norm_sq_of_higher_character
    (hf : ∀ g g', f (g * g') = f g + f g')
    (hfix : ∀ t ∈ O, R (h t) Φ = Φ)
    (hphase : ∀ z ∈ Z, R z Φ = θ (c z) • Φ)
    (hconj : ∀ z ∈ Z, ∀ k, k⁻¹ * z * k ∈ Z ∧ c (k⁻¹ * z * k) = c z)
    (hcomm : ∀ g t, t ∈ O → g * h t * g⁻¹ * (h t)⁻¹ ∈ Z ∧
      c (g * h t * g⁻¹ * (h t)⁻¹) = t * f g)
    (hcond : ∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1)
    (hi : Integrable (fun g => R g Φ) μ) :
    ‖∫ g, R g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 * (⨆ u, μ.real {g | f g - u ∈ O}) :=
  norm_integral_sq_le_coset_sup hi (fun g => (R g).norm_map Φ) fun _ _ hne =>
    central_orthogonal R hf hfix (phase_on_commutator R hphase hconj hcomm) hcond hne

end Manin
