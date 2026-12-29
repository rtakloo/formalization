import HilbertWhittakerProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! §24. The real lowest vector has positive support. The
multiplicative measure on the real line contributes one power
of the absolute value in the denominator. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set

theorem mellinReal_indicator (l : ℕ) (s : ℂ) :
    (fun y : ℝ => lowestWhittaker l y * (↑|y| : ℂ) ^ s / (↑|y| : ℂ)) =
      (Ioi (0 : ℝ)).indicator (fun y : ℝ => (y : ℂ) ^ (l + s - 1) *
        Complex.exp (-((↑(2 * Real.pi : ℝ) : ℂ) * y))) := by
  funext y
  by_cases hy : 0 < y
  · have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    rw [indicator_of_mem (mem_Ioi.mpr hy),lowestWhittaker,if_pos hy,abs_of_pos hy,
      Complex.cpow_sub _ _ hn,Complex.cpow_add _ _ hn,Complex.cpow_one,Complex.cpow_natCast,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp,
      show -2 * Real.pi * y = -(2 * Real.pi * y) by ring,
      Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  rw [indicator_of_not_mem (show y ∉ Ioi (0 : ℝ) from hy),lowestWhittaker,if_neg hy,
    zero_mul,zero_div]

theorem mellinReal (l : ℕ) (s : ℂ) (hs : 0 < ((l : ℂ) + s).re) :
    Integrable (fun y : ℝ => lowestWhittaker l y * (↑|y| : ℂ) ^ s / (↑|y| : ℂ)) ∧
    (∫ y : ℝ, lowestWhittaker l y * (↑|y| : ℂ) ^ s / (↑|y| : ℂ)) =
      Complex.Gamma (l + s) / (↑(2 * Real.pi : ℝ) : ℂ) ^ ((l : ℂ) + s) := by
  have hr : 0 < 2 * Real.pi := by positivity
  have hn : (↑(2 * Real.pi : ℝ) : ℂ) ^ ((l : ℂ) + s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
  have harg : (↑(2 * Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  suffices he : (∫ y : ℝ, lowestWhittaker l y * (↑|y| : ℂ) ^ s / (↑|y| : ℂ)) =
      Complex.Gamma (l + s) / (↑(2 * Real.pi : ℝ) : ℂ) ^ ((l : ℂ) + s) from
    ⟨Integrable.of_integral_ne_zero
      (he.trans_ne (div_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs) hn)),he⟩
  rw [mellinReal_indicator,integral_indicator measurableSet_Ioi,
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr,one_div,Complex.inv_cpow _ _ harg,
    mul_comm,div_eq_mul_inv]

theorem mellinReal_zero (l : ℕ) (hl : 0 < l) :
    (∫ y : ℝ, lowestWhittaker l y / (↑|y| : ℂ)) =
      ↑(Real.Gamma l / (2 * Real.pi) ^ l) := by
  have hs : 0 < ((l : ℂ) + 0).re := by simp [hl]
  simpa only [Complex.cpow_zero,mul_one,add_zero,Complex.cpow_natCast,Complex.ofReal_div,
    Complex.ofReal_pow,← Complex.Gamma_ofReal,Complex.ofReal_natCast] using (mellinReal l 0 hs).2

end QuadraticTwists.Hilbert.Hecke
