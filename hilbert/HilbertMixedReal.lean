import HilbertMixedShift
import HilbertUpperProfile
import HilbertEulerScalar

/-! §25, v1 lines 5686–5696. The positive real identity profile
and the phase under left multiplication by the Weyl matrix. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex

theorem mixed_real_identity (n : ℕ) (z b : ℝ) :
    realProjector n (mixedMatrix z none b) =
      if 0 < z then upperScalar n * upperProfile n z (-b) else 0 := by
  by_cases hz : 0 < z
  · rw [if_pos hz,← upper_profile_eq n hz]
    have hm : mixedMatrix z none b = z⁻¹ • !![1,b;0,z] := by
      rw [mixedMatrix_none]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [div_eq_mul_inv,hz.ne',mul_comm]
    rw [hm,neg_neg]
    have hs := inv_pos.mpr hz
    unfold realProjector
    simp only [Matrix.det_smul,Fintype.card_fin,Matrix.det_fin_two,Matrix.of_apply,
      Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.empty_val',
      mul_zero,sub_zero,one_mul,mul_one,if_pos hz,if_pos (mul_pos (sq_pos_of_pos hs) hz),
      Matrix.smul_apply,smul_eq_mul,ofReal_zero,add_zero,ofReal_one,ofReal_mul]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le,ofReal_mul,mul_pow (↑z⁻¹:ℂ)]
    rw [show -((↑z⁻¹:ℂ) * b) + I * ((↑z⁻¹:ℂ) + (↑z⁻¹:ℂ) * z) =
        (↑z⁻¹:ℂ) * (-(b:ℂ) + I * ((z:ℂ)+1)) by ring,
      mul_pow (↑z⁻¹:ℂ),mul_left_comm _ ((↑z⁻¹:ℂ)^(n+1)),
      mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))]
  rw [if_neg hz,realProjector,mixedMatrix_det,if_neg (mt inv_pos.mp hz)]

theorem mixed_real_left (n : ℕ) (even : Even (n+1)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    realProjector n (mixed 0 * M) = (-1:ℂ)^((n+1)/2) * realProjector n M := by
  let D := fun A : Matrix (Fin 2) (Fin 2) ℝ =>
    -(A 0 1:ℂ) + A 1 0 + I * ((A 0 0:ℂ) + A 1 1)
  have hd : D M = I * D (mixed 0 * M) := by
    simp only [D,Matrix.mul_apply,Fin.sum_univ_two]
    simp [mixed]
    linear_combination ((M 1 0:ℂ) - (M 0 1:ℂ)) * I_sq
  have hi : I^(n+1) = (-1:ℂ)^((n+1)/2) := by
    rw [← I_sq,← pow_mul,Nat.mul_div_cancel' even.two_dvd]
  have hw : (mixed (0:ℝ)).det = 1 := by simp [mixed,Matrix.det_fin_two]
  unfold realProjector
  rw [Matrix.det_mul,hw,one_mul]
  split
  · change _ / D (mixed 0 * M) ^ (n+1) = _ * (_ / D M ^ (n+1))
    rw [hd,mul_pow I,← hi,← mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero _ I_ne_zero)]
  rw [mul_zero]

theorem mixed_real_weyl (n : ℕ) (even : Even (n+1)) (z b : ℝ) :
    realProjector n (mixedMatrix z (some 0) b) =
      (-1:ℂ)^((n+1)/2) * realProjector n (mixedMatrix z⁻¹ none b) := by
  by_cases hz : z = 0
  · simp [hz,realProjector,mixedMatrix_det]
  rw [mixedMatrix_weyl_left z b hz,real_scalar n even _ (inv_ne_zero hz),mixed_real_left n even]

end QuadraticTwists.Hilbert.Hecke
