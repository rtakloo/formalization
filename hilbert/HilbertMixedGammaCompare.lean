import HilbertMixedStirling
import HilbertMixedGammaShape

/-! §25. Compare the signed Fourier envelope at half-weight l
to the fourth-weight profile at the scaled argument. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real

theorem mixed_gamma_compare : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l → ∀ u : ℝ, 0 < u →
    u^l * Real.exp (-(2*π)*u) ≤ (C * Real.sqrt l * (Real.Gamma l / (2*π)^l)) *
      upperDecay 4 (u / ((l:ℝ)/(2*π))) := by
  obtain ⟨A,hA,ha⟩ := mixed_stirling
  refine ⟨A * (8 * Real.exp 2),by positivity,?_⟩
  intro l hl u hu
  have hp : 0 < (l:ℝ) := by exact_mod_cast (by omega : 0 < l)
  let y := u / ((l:ℝ)/(2*π))
  have hy : 0 < y := by unfold y; positivity
  have h1 : (l:ℝ) * (-y) = -(2*π)*u := by
    unfold y
    field_simp
    ring
  have h2 : u * Real.exp (-y) =
      (((l:ℝ) / Real.exp 1) * (y * Real.exp (1-y))) / (2*π) := by
    rw [sub_eq_add_neg,Real.exp_add]
    unfold y
    field_simp
    ring
  have hg : 0 < Real.Gamma l := Real.Gamma_pos_of_pos hp
  calc
    _ = (((l:ℝ) / Real.exp 1)^l * (y * Real.exp (1-y))^l) / (2*π)^l := by
      rw [← h1,Real.exp_nat_mul,← mul_pow,h2,div_pow,mul_pow]
    _ ≤ (A * Real.sqrt l * Real.Gamma l * (8 * Real.exp 2 * upperDecay 4 y)) / (2*π)^l :=
      div_le_div_of_nonneg_right
        (mul_le_mul (ha l hl) (mixed_gamma_shape l hl y hy) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by unfold y; ring

end QuadraticTwists.Hilbert.Hecke
