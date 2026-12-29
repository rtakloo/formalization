import HilbertMixedScaleCutoff
import HilbertMixedGammaIntegral

/-! §25. The uniform Gamma estimate in the full weight 2l. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory

theorem mixed_gamma_uniform : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l → ∀ t : ℝ, t ≠ 0 →
    (∫ z, mixedGammaRadial l t z) ≤
      (Real.Gamma l / (2*π)^l) * (C * Real.sqrt (2*(l:ℝ)) / (1+2*(l:ℝ)*|t|)^2) := by
  obtain ⟨A,hA,h⟩ := mixed_gamma_integral
  refine ⟨A * (1+4*π)^2,by positivity,?_⟩
  intro l hl t ht
  have hp : 0 < (l:ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hg := Real.Gamma_pos_of_pos hp
  refine (h l hl t ht).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (mixed_scale_cutoff l hl t ht) (by positivity :
    0 ≤ A * Real.sqrt l * (Real.Gamma l / (2*π)^l))).trans ?_
  calc
    _ = (Real.Gamma l / (2*π)^l) * (A * (1+4*π)^2 * Real.sqrt l /
        (1+2*(l:ℝ)*|t|)^2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.sqrt_le_sqrt (by linarith)

end QuadraticTwists.Hilbert.Hecke
