import QuadraticTwists.ClassicalFourLegendre
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Pointwise cosine approximation on the discrete convolution in Lemma 4.1 -/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Real Set

def angle (x y : ℝ) := 2 * arctan √(x/y)

variable {x y r k A : ℝ} {φ : ℝ → ℝ}

theorem angle_range (hx : 0 < x) (hy : 0 < y) : angle x y ∈ Ioo 0 π := by
  have ha := arctan_lt_arctan (show 0 < √(x/y) by positivity)
  rw [arctan_zero] at ha
  unfold angle
  constructor <;> linarith [arctan_lt_pi_div_two √(x/y)]

theorem z_angle (hx : 0 < x) (hy : 0 < y) : (1 - cos (angle x y))/2 = x/(x+y) := by
  rw [angle,cos_two_mul,cos_arctan,div_pow,one_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  ring

theorem sin_angle (hx : 0 < x) (hy : 0 < y) : sin (angle x y) = 2 * √(x*y)/(x+y) := by
  rw [angle,sin_two_mul,sin_arctan,cos_arctan,mul_assoc,div_mul_div_comm,
    ← pow_two,sq_sqrt (by positivity),sq_sqrt (by positivity),sqrt_div hx.le,sqrt_mul hx.le]
  field_simp
  linear_combination -2 * √x * (x+y) * (sq_sqrt hy.le)

theorem coefficient (hx : 0 < x) (hy : 0 < y) :
    √(sin (angle x y)) * √(x+y) = √2 * (x*y)^(1/4:ℝ) := by
  rw [sin_angle hx hy,sqrt_div (by positivity),div_mul_cancel₀ _ (by positivity),sqrt_mul (by positivity)]
  congr 1
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (by positivity)]
  norm_num

theorem discrete_error (h : Legendre k A φ) (hk : 1/2 < k) (hx : 0 < x) (hy : 0 < y)
    (hr : x+y = r) :
    |φ (x/r)/√r - A/√2 / (x*y)^(1/4:ℝ) *
      cos ((2*k-1)*(arctan √(x/y)-π/4))| ≤
      |A|/(4*(k-1/2)) * r / (x*y)^(3/4:ℝ) := by
  subst r
  have hs := sin_pos_of_mem_Ioo (angle_range hx hy)
  have hp := sub_pos.mpr hk
  have he := legendre_error h hk (angle_range hx hy)
  rw [z_angle hx hy,show (k-1/2)*(angle x y-π/2) = (2*k-1)*(arctan √(x/y)-π/4)
      by unfold angle; ring] at he
  let c := cos ((2*k-1)*(arctan √(x/y)-π/4))
  change |φ (x/(x+y))/√(x+y) - A/√2 / (x*y)^(1/4:ℝ) * c| ≤ _
  rw [div_div,← coefficient hx hy,show
      φ (x/(x+y))/√(x+y) - A/(√(sin (angle x y))*√(x+y)) * c =
      (√(sin (angle x y))*φ (x/(x+y)) - A*c)/(√(sin (angle x y))*√(x+y)) by
        field_simp; ring,
    abs_div,abs_of_pos (show 0 < √(sin (angle x y))*√(x+y) by positivity)]
  apply (div_le_div_of_nonneg_right he (by positivity)).trans
  rw [coefficient hx hy,sin_angle hx hy]
  calc
    _ = |A|/(4*(k-1/2)) * (x+y) / (x*y)^(3/4:ℝ) / (2*√2) := by
      rw [sqrt_eq_rpow (x*y),show (3/4:ℝ)=1/2+1/4 by norm_num,rpow_add (by positivity)]
      field_simp
      ring
    _ ≤ _ := div_le_self (by positivity) (by nlinarith [Real.one_le_sqrt.mpr (show (1:ℝ) ≤ 2 by norm_num)])

end QuadraticTwists.ClassicalFour
