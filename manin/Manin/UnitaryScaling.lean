import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace Manin
open MeasureTheory MeasureTheory.Measure

theorem unitary_real_scaling (a : ℝˣ) :
    Measure.map (fun x : ℝ => a.val * x) volume =
      ENNReal.ofReal ((‖a.val‖ ^ 1)⁻¹) • (volume : Measure ℝ) := by
  simpa [Real.norm_eq_abs, smul_eq_mul, abs_inv] using map_addHaar_smul (volume : Measure ℝ) a.ne_zero

theorem unitary_complex_scaling (a : ℂˣ) :
    Measure.map (fun z : ℂ => a.val * z) volume =
      ENNReal.ofReal ((‖a.val‖ ^ 2)⁻¹) • (volume : Measure ℂ) := by
  have hr : ‖a.val‖ ≠ 0 := norm_ne_zero_iff.mpr a.ne_zero
  let u : ℂ := a.val / (‖a.val‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, norm_div, hr]
  have h : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := {
    toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ u h).restrictScalars ℝ
    norm_map' := fun z => by change ‖u * z‖ = _; rw [norm_mul, hu, one_mul] }
  have he : (fun z : ℂ => a.val * z) = (fun z : ℂ => ‖a.val‖ • z) ∘ e := by
    funext z
    change a.val * z = ‖a.val‖ • (u * z)
    rw [Complex.real_smul, ← mul_assoc, show (‖a.val‖ : ℂ) * u = a.val from
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr)]
  rw [he, ← Measure.map_map (by fun_prop) e.continuous.measurable, e.measurePreserving.map_eq,
    map_addHaar_smul _ hr, Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
end Manin
