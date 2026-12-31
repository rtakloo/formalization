import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A19. Multiplicative volumes of the real and complex annuli with
logarithmic radius between zero and one. -/

namespace Manin

open MeasureTheory MeasureTheory.Measure Set
open scoped Real

private theorem box_radial :
    (∫ r in Ioi (0 : ℝ), (Icc (1 : ℝ) (Real.exp 1)).indicator (fun x => 1 / x) r) = 1 := by
  have hi : Icc (1 : ℝ) (Real.exp 1) ⊆ Ioi (0 : ℝ) :=
    fun _ hr => lt_of_lt_of_le zero_lt_one hr.1
  have hle : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hi,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    integral_one_div_of_pos zero_lt_one (Real.exp_pos 1), div_one, Real.log_exp]

theorem unitary_real_box :
    (∫ x in {x : ℝ | |x| ∈ Icc 1 (Real.exp 1)}, 1 / |x|) = 2 := by
  let f := (Icc (1 : ℝ) (Real.exp 1)).indicator (fun x => 1 / x)
  have hs : MeasurableSet {x : ℝ | |x| ∈ Icc 1 (Real.exp 1)} :=
    measurableSet_Icc.preimage (continuous_abs.measurable)
  rw [← integral_indicator hs]
  calc
    _ = ∫ x : ℝ, f |x| := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [f, Set.indicator, Set.mem_setOf_eq]
      split_ifs <;> rfl
    _ = 2 := by
      rw [integral_comp_abs, show (∫ x in Ioi (0 : ℝ), f x) = 1 from box_radial, mul_one]

private theorem box_polar (f : ℝ → ℝ) :
    (∫ z : ℂ, f ‖z‖) = (∫ r : ℝ in Ioi 0, r * f r) * (2 * π) := by
  have ha : (∫ _θ : ℝ in Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
      sub_neg_eq_add, ← two_mul, smul_eq_mul, mul_one]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, ← ha,
    ← setIntegral_prod_mul, volume_eq_prod]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  rw [Complex.norm_polarCoord_symm, abs_of_pos (mem_Ioi.mp hp.1), smul_eq_mul, mul_one]

theorem unitary_complex_box :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc 1 (Real.exp 1)}, 2 / ‖z‖ ^ 2) = 4 * π := by
  let f := (Icc (1 : ℝ) (Real.exp 1)).indicator (fun x => 2 / x ^ 2)
  let g := (Icc (1 : ℝ) (Real.exp 1)).indicator (fun x => 1 / x)
  have hr : (∫ r : ℝ in Ioi 0, r * f r) = 2 := by
    calc
      _ = ∫ r : ℝ in Ioi 0, 2 * g r := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hne := (mem_Ioi.mp hr).ne'
        by_cases h : r ∈ Icc (1 : ℝ) (Real.exp 1)
        · rw [show f r = 2 / r ^ 2 from indicator_of_mem h _,
            show g r = 1 / r from indicator_of_mem h _]
          field_simp
          ring
        · simp [f, g, h]
      _ = 2 := by
        rw [integral_const_mul, show (∫ r : ℝ in Ioi 0, g r) = 1 from box_radial, mul_one]
  have hs : MeasurableSet {z : ℂ | ‖z‖ ∈ Icc 1 (Real.exp 1)} :=
    measurableSet_Icc.preimage (continuous_norm.measurable)
  rw [← integral_indicator hs]
  calc
    _ = ∫ z : ℂ, f ‖z‖ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [f, Set.indicator, Set.mem_setOf_eq]
      split_ifs <;> rfl
    _ = 4 * π := by rw [box_polar, hr]; ring

end Manin
