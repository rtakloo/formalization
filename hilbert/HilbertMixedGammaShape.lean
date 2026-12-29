import HilbertMixedSignedMass

/-! §25. A uniform comparison to the k = 4 absolute profile. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real

theorem mixed_gamma_shape (l : ℕ) (hl : 2 ≤ l) (y : ℝ) (hy : 0 < y) :
    (y * Real.exp (1-y))^l ≤ (8 * Real.exp 2) * upperDecay 4 y := by
  have hm : y * Real.exp (1-y) ≤ 1 := by
    rw [show 1-y = -(y-1) by ring,Real.exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp (y-1)]
  have hb : (1+y)^3 ≤ 8 * Real.exp (2*y) := by
    have ha : 1+y ≤ 2 * Real.exp (y/2) := by linarith [add_one_le_exp (y/2)]
    refine (pow_le_pow_left₀ (by positivity) ha 3).trans ?_
    rw [mul_pow,← Real.exp_nat_mul,show (2:ℝ)^3 = 8 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    push_cast
    linarith
  refine (pow_le_pow_of_le_one (by positivity) hm hl).trans ?_
  rw [upperDecay,show (4:ℝ)/2 = 2 by norm_num,show (4:ℝ)-1 = 3 by norm_num,
    Real.rpow_two,show (1+y)^(3:ℝ) = (1+y)^3 by norm_cast,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [show (y^2 * Real.exp (2*(1-y))) * (8*Real.exp (2*y)) =
    8 * (Real.exp (2*(1-y))*Real.exp (2*y)) * y^2 by ring,
    ← Real.exp_add,show 2*(1-y)+2*y=2 by ring]

end QuadraticTwists.Hilbert.Hecke
