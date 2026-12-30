import Manin.CentralContraction
import Mathlib.Tactic.Linarith

/-! Proposition 6.1, Step 2. Apply the two estimates of Lemma 5.1
to a translated average on one slice. -/

namespace Manin
open MeasureTheory

variable {G F E : Type*} [Group G] [Field F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [MeasurableSpace G]
    (R : G →* (E ≃ₗᵢ[ℂ] E)) {μ : Measure G} [IsProbabilityMeasure μ]
    {f : G → F} {O : AddSubgroup F} {θ : F → ℂ} {h : F → G} {Φ : E}
    {Z : Set G} {c : G → F} {ρ : ℝ}

/- The left translation in the definition of the slice operator does
not change its norm. -/
omit [IsProbabilityMeasure μ] [CompleteSpace E] in
theorem slice_norm_of_square (g₀ : G) (hρ : 0 ≤ ρ)
    (hsq : ‖∫ g, R g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 * ρ ^ 2) :
    ‖R g₀⁻¹ (∫ g, R g Φ ∂μ)‖ ≤ ρ * ‖Φ‖ := by
  rw [LinearIsometryEquiv.norm_map]
  apply le_of_sq_le_sq _ (mul_nonneg hρ (norm_nonneg _))
  rw [mul_pow, mul_comm]
  exact hsq

omit [Field F] [IsProbabilityMeasure μ] in
theorem first_slice_contraction (g₀ : G) (hρ : 0 ≤ ρ)
    (hphase : ∀ g, R g Φ = θ (f g) • Φ)
    (hchar : ‖∫ g, θ (f g) ∂μ‖ ≤ ρ) :
    ‖R g₀⁻¹ (∫ g, R g Φ ∂μ)‖ ≤ ρ * ‖Φ‖ := by
  apply slice_norm_of_square R g₀ hρ
  rw [norm_sq_of_first_character R hphase]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hchar _) (sq_nonneg _)

theorem higher_slice_contraction (g₀ : G) (hρ : 0 ≤ ρ)
    (hf : ∀ g g', f (g * g') = f g + f g')
    (hfix : ∀ t ∈ O, R (h t) Φ = Φ)
    (hphase : ∀ z ∈ Z, R z Φ = θ (c z) • Φ)
    (hconj : ∀ z ∈ Z, ∀ k, k⁻¹ * z * k ∈ Z ∧ c (k⁻¹ * z * k) = c z)
    (hcomm : ∀ g t, t ∈ O → g * h t * g⁻¹ * (h t)⁻¹ ∈ Z ∧
      c (g * h t * g⁻¹ * (h t)⁻¹) = t * f g)
    (hcond : ∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1)
    (hi : Integrable (fun g => R g Φ) μ)
    (hcoset : ∀ u, μ.real {g | f g - u ∈ O} ≤ ρ ^ 2) :
    ‖R g₀⁻¹ (∫ g, R g Φ ∂μ)‖ ≤ ρ * ‖Φ‖ := by
  apply slice_norm_of_square R g₀ hρ
  exact (norm_sq_of_higher_character R hf hfix hphase hconj hcomm hcond hi).trans
    (mul_le_mul_of_nonneg_left (ciSup_le hcoset) (sq_nonneg _))

theorem common_slice_rate {a : ℝ} (ha : a < 1) :
    0 < max a (1 / 2) ∧ max a (1 / 2) < 1 ∧ a ≤ max a (1 / 2) ∧
    ∀ C q : ℝ, 0 < q → 4 * C ≤ q → C / q ≤ (max a (1 / 2)) ^ 2 := by
  refine ⟨lt_max_of_lt_right (by norm_num),max_lt ha (by norm_num),le_max_left _ _,?_⟩
  intro C q hq hC
  have h : C / q ≤ (1 / 2 : ℝ) ^ 2 := (div_le_iff₀ hq).mpr (by linarith)
  exact h.trans (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _)

end Manin
