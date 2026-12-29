import HilbertMixedRadialScale

/-! §25. Convert the scaled radial minimum to a smooth upper
bound in the full weight 2l. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real

theorem mixed_scale_cutoff (l : ℕ) (hl : 2 ≤ l) (t : ℝ) (ht : t ≠ 0) :
    min 1 (|((l:ℝ)/(2*π))*t|^(-(2:ℝ))) ≤ (1+4*π)^2 / (1+2*(l:ℝ)*|t|)^2 := by
  let x := |((l:ℝ)/(2*π))*t|
  have hp : 0 < (l:ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hx : 0 < x := abs_pos.mpr (mul_ne_zero (by positivity) ht)
  have he : 2*(l:ℝ)*|t| = 4*π*x := by
    unfold x
    rw [abs_mul,abs_of_pos (by positivity : 0 < (l:ℝ)/(2*π))]
    field_simp
    ring
  rw [he]
  rcases le_total x 1 with h|h
  · refine (min_le_left _ _).trans ?_
    rw [one_le_div (by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add_left (mul_le_of_le_one_right (by positivity) h) _
  refine (min_le_right _ _).trans ?_
  change x^(-(2:ℝ)) ≤ _
  rw [rpow_neg hx.le,rpow_two,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add_right h _

end QuadraticTwists.Hilbert.Hecke
