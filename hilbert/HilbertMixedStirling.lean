import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! §25. Convert Mathlib's positive lower bound on the Stirling
sequence to the Gamma normalization of the mixed integral. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real

theorem mixed_stirling : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l →
    ((l:ℝ) / Real.exp 1)^l ≤ C * Real.sqrt l * Real.Gamma (l:ℝ) := by
  obtain ⟨a,ha,h⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  intro l hl
  have hp : 0 < (l:ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hb := h (l-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l),Stirling.stirlingSeq,le_div_iff₀ (by positivity),
    ← Real.Gamma_nat_eq_factorial,Real.Gamma_add_one hp.ne'] at hb
  apply le_of_mul_le_mul_left _ (show 0 < a * Real.sqrt l by positivity)
  calc
    _ ≤ a * Real.sqrt (2*l) * ((l:ℝ) / Real.exp 1)^l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) ha.le) (by positivity)
    _ ≤ (l:ℝ) * Real.Gamma (l:ℝ) := by rw [mul_assoc]; exact hb
    _ = _ := by
      rw [show a * Real.sqrt l * (a⁻¹ * Real.sqrt l * Real.Gamma l) =
        (a*a⁻¹) * (Real.sqrt l)^2 * Real.Gamma l by ring,
        mul_inv_cancel₀ ha.ne',one_mul,Real.sq_sqrt hp.le]

end QuadraticTwists.Hilbert.Hecke
