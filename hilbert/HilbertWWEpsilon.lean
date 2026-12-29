import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! §24. Enlarge the powers in the sharp WW bound. Positivity of
the two bases recovers the sign of the cost from the bound itself. -/
namespace QuadraticTwists.Hilbert.Hecke

theorem ww_enlarge {m K ε δ c d : ℝ} (hm : 1 ≤ m) (hK : m ≤ K)
    (he : 0 < ε) (hd : δ ≤ ε) (h : |d| ≤ c * K^(-3+δ) * m^(3/2:ℝ)) :
    |d| ≤ c * K^(-3+ε) * m^(3/2+ε) := by
  have mp := zero_lt_one.trans_le hm
  have kp := mp.trans_le hK
  have hk := nonneg_of_mul_nonneg_left ((abs_nonneg d).trans h)
    (Real.rpow_pos_of_pos mp _)
  have hc := nonneg_of_mul_nonneg_left hk (Real.rpow_pos_of_pos kp _)
  have hx := Real.rpow_le_rpow_of_exponent_le (hm.trans hK) (add_le_add_left hd (-3))
  have hy := Real.rpow_le_rpow_of_exponent_le hm (le_add_of_nonneg_right (a:=(3/2:ℝ)) he.le)
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx hc) hy
    (Real.rpow_nonneg mp.le _) (mul_nonneg hc (Real.rpow_nonneg kp.le _)))

end QuadraticTwists.Hilbert.Hecke
