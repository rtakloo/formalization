import HilbertMixedGammaCompare
import HilbertMixedRadialScale

/-! §25. Integrability and uniform size of the signed radial envelope. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory

theorem mixed_gamma_integral : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l → ∀ t : ℝ, t ≠ 0 →
    Integrable (mixedGammaRadial l t) ∧
    (∫ z, mixedGammaRadial l t z) ≤
      C * Real.sqrt l * (Real.Gamma l / (2*π)^l) *
        min 1 (|((l:ℝ)/(2*π))*t|^(-(2:ℝ))) := by
  obtain ⟨A,hA,h⟩ := mixed_gamma_compare
  refine ⟨A * (2*π),by positivity,?_⟩
  intro l hl t ht
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hg := Real.Gamma_pos_of_pos hl'
  let a := (l:ℝ)/(2*π)
  let B := A * Real.sqrt l * (Real.Gamma l / (2*π)^l)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨hi,hh⟩ := mixed_radial_scale ha ht
  have hp (z : ℝ) : 0 ≤ mixedGammaRadial l t z := by
    unfold mixedGammaRadial
    split
    · rename_i hz
      have := mixed_ratio_pos hz t
      positivity
    exact le_rfl
  have hd (z : ℝ) : mixedGammaRadial l t z ≤ B * mixedScaleProfile a t z := by
    rw [mixedGammaRadial,mixedScaleProfile]
    split
    · rename_i hz
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h l hl _ (mixed_ratio_pos hz t)) hz.le
    simp
  have hm : Integrable (mixedGammaRadial l t) := by
    apply (hi.const_mul B).mono'
    · apply Measurable.aestronglyMeasurable
      unfold mixedGammaRadial
      apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
      · unfold mixedRatio; fun_prop
      exact measurable_const
    exact Filter.Eventually.of_forall fun z => by rw [norm_of_nonneg (hp z)]; exact hd z
  refine ⟨hm,(integral_mono hm (hi.const_mul B) hd).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hh hb).trans_eq ?_
  unfold B a
  ring

end QuadraticTwists.Hilbert.Hecke
