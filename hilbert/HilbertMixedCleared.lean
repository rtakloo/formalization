import HilbertMixedReal

/-! §25. Clear the real regular denominator with the positive
torus coordinate. The phase is retained before factorization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex

theorem mixed_cleared (n : ℕ) (z t b : ℝ) (hz : 0 < z) :
    realProjector n (mixedMatrix z (some t) b) =
      upperScalar n * I^(n+1) * (Real.sqrt z:ℂ)^(n+1) /
        ((b:ℂ)*t+1+z+I*(-(t:ℂ)+b*z))^(n+1) := by
  have hs : Real.sqrt z⁻¹ = Real.sqrt z / z := by
    rw [Real.sqrt_inv,eq_div_iff hz.ne']
    conv_lhs => rhs; rw [← Real.sq_sqrt hz.le]
    rw [pow_two,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hz).ne']
  have hn : (z:ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  rw [realProjector,mixedMatrix_det,if_pos (inv_pos.mpr hz),mixedMatrix_regular,hs]
  simp only [Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.empty_val',ofReal_div,ofReal_neg,ofReal_add,ofReal_mul,ofReal_one]
  rw [show -(-((b:ℂ)*t+1)/z) + 1 + I * (-(t:ℂ)/z + b) =
      ((b:ℂ)*t+1+z+I*(-(t:ℂ)+b*z))/z by field_simp]
  rw [div_pow,div_pow,← mul_div_assoc,div_div_div_cancel_right₀ (pow_ne_zero _ hn),
    mul_pow (2:ℂ),upperScalar,← mul_assoc]

theorem mixed_real_nonpos (n : ℕ) (z t b : ℝ) (hz : z ≤ 0) :
    realProjector n (mixedMatrix z (some t) b) = 0 := by
  rw [realProjector,mixedMatrix_det,if_neg (mt inv_pos.mp (not_lt.mpr hz))]

end QuadraticTwists.Hilbert.Hecke
