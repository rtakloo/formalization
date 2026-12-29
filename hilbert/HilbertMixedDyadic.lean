import HilbertAbsoluteWW

/-! §25. Dyadic boxes for the regular mixed orbit. The central
interval takes index zero, so no negative indices are needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Boxes

def mixedIndex (x : ℝ) : ℕ := (dyadic (max 1 |x|)).toNat

theorem mixed_index_box (x : ℝ) :
    max 1 |x| ≤ (2:ℝ)^mixedIndex x ∧ (2:ℝ)^mixedIndex x ≤ 2 * max 1 |x| := by
  have hh : 1 ≤ max 1 |x| := le_max_left _ _
  have hp : 0 ≤ dyadic (max 1 |x|) := by
    unfold dyadic
    exact Int.ceil_nonneg (Real.logb_nonneg (by norm_num) hh)
  have he : side (dyadic (max 1 |x|)) = (2:ℝ)^mixedIndex x := by
    unfold mixedIndex side
    rw [← Real.rpow_natCast,← Int.cast_natCast,Int.toNat_of_nonneg hp]
  simpa only [he] using dyadic_box (zero_lt_one.trans_le hh)

theorem mixed_index_zero {x : ℝ} (hx : |x| ≤ 1) : mixedIndex x = 0 := by
  simp [mixedIndex,max_eq_left hx,dyadic]

end QuadraticTwists.Hilbert.Hecke
