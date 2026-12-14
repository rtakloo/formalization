import QuadraticTwists.SatoTate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The Sato–Tate density in the eigenvalue coordinate -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open MeasureTheory Real

/-- Conversion from the angular formula in §11 to the density in
Corollary 1.5 for continuous tests. -/
theorem satoTate_semicircle {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x, g x.val ∂satoTate) =
      ∫ x in (-2:ℝ)..2, √(4-x^2) / (2*π) * g x := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 π) :
      HasDerivAt (fun a => 2*cos a) (2 * -sin t) t :=
    (hasDerivAt_cos t).const_mul 2
  have hc : Continuous (fun x : ℝ => √(4-x^2) / (2*π) * g x) := by fun_prop
  have hs := intervalIntegral.integral_comp_mul_deriv hd
    (by fun_prop : ContinuousOn (fun t => 2 * -sin t) (Set.uIcc 0 π)) hc
  rw [cos_zero,cos_pi,mul_one,mul_neg_one,intervalIntegral.integral_symm (-2:ℝ) 2] at hs
  rw [satoTate_integral (g := fun x => g x.val) (hg.comp continuous_subtype_val)]
  apply neg_injective
  rw [← hs,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le pi_pos.le] at ht
  have h : √(4-(2*cos t)^2) = 2*sin t := by
    rw [show 4-(2*cos t)^2 = (2*sin t)^2 by nlinarith [sin_sq_add_cos_sq t],
      Real.sqrt_sq (mul_nonneg (by norm_num) (sin_nonneg_of_mem_Icc ht))]
  simp only [Function.comp_apply,stCoord,stWeight,h]
  ring

end QuadraticTwists.Arithmetic.Transfer
