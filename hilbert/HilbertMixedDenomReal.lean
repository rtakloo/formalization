import HilbertMixedReal

/-! §25. The complex shift and the completed square in the regular orbit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex

def mixedRatio (z t : ℝ) := z / (z^2+t^2)
def mixedOffset (z t : ℝ) := t / (z^2+t^2)

theorem mixed_ratio_pos {z : ℝ} (hz : 0 < z) (t : ℝ) : 0 < mixedRatio z t := by
  unfold mixedRatio
  positivity

theorem mixed_real_factor (z t b : ℝ) (hz : 0 < z) :
    (b:ℂ)*t+1+z+I*(-(t:ℂ)+b*z) =
    ((z:ℂ)-t*I) * (((1+mixedRatio z t:ℝ):ℂ) + ((b+mixedOffset z t:ℝ):ℂ)*I) := by
  have h : ((z:ℂ)-t*I) * ((z:ℂ)+t*I) = ((z^2+t^2:ℝ):ℂ) := by
    push_cast
    linear_combination -(t:ℂ)^2 * Complex.I_sq
  have hd : (↑(z^2+t^2:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have ha : ((z:ℂ)-t*I) * ((mixedRatio z t:ℂ)+(mixedOffset z t:ℂ)*I) = 1 := by
    simp only [mixedRatio,mixedOffset,ofReal_div,div_mul_eq_mul_div,← add_div,← mul_div_assoc,h,
      div_self hd]
  push_cast
  linear_combination -ha + (t:ℂ)*b*Complex.I_sq

theorem mixed_real_square (z t b : ℝ) (hz : 0 < z) :
    ‖(b:ℂ)*t+1+z+I*(-(t:ℂ)+b*z)‖^2 =
      (z^2+t^2)*(b+mixedOffset z t)^2+(z^2+t^2+z)^2/(z^2+t^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [mixedOffset]
  have h : z^2+t^2 ≠ 0 := by positivity
  field_simp
  ring

end QuadraticTwists.Hilbert.Hecke
