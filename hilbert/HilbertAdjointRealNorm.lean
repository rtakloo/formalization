import HilbertRealDensityTransport
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! §29, v1 lines 6716–6760 and §24 lines 5436–5443. The formula below
is definitionally the function lowestWhittaker (k/2) in HilbertWhittakerProduct.
Both signs have measure dy/|y|, but only the positive sign contributes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
open scoped ENNReal

theorem adjoint_real_norm (k : ℕ) (hk : 0 < k) (he : Even k) :
    let W := fun y : ℝ => if 0 < y then
      (↑(y^(k/2) * Real.exp (-2*Real.pi*y)) : ℂ) else 0
    Integrable (fun y : ℝˣ => ‖W y.val‖ ^ 2) mixedRealUnitsMeasure ∧
    (∫ y : ℝˣ, ‖W y.val‖ ^ 2 ∂mixedRealUnitsMeasure) =
      Real.Gamma k / (4 * Real.pi)^k := by
  intro W
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 < 4 * Real.pi := by positivity
  suffices h : (∫ y : ℝˣ, ‖W y.val‖ ^ 2 ∂mixedRealUnitsMeasure) =
      Real.Gamma k / (4 * Real.pi)^k from
    ⟨Integrable.of_integral_ne_zero (h.trans_ne (div_ne_zero
      (Real.Gamma_pos_of_pos hp).ne' (pow_ne_zero _ hr.ne'))), h⟩
  let f := fun y : ℝ => ENNReal.ofReal (|y|⁻¹)
  have hm : Measurable f := by unfold f; fun_prop
  have ht : ∀ᵐ y : ℝ ∂volume, f y < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have h : (fun y : ℝ => (f y).toReal • ‖W y‖ ^ 2) =
      (Ioi (0 : ℝ)).indicator (fun y : ℝ => y ^ ((k : ℝ) - 1) *
        Real.exp (-(4 * Real.pi * y))) := by
    funext y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.mpr hy), show (f y).toReal = |y|⁻¹ from
        ENNReal.toReal_ofReal (by positivity), abs_of_pos hy, smul_eq_mul,
        Real.rpow_sub hy, Real.rpow_natCast, Real.rpow_one]
      unfold W
      rw [if_pos hy, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        ← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp he),
        sq (Real.exp _), ← Real.exp_add,
        show -2 * Real.pi * y + -2 * Real.pi * y = -(4 * Real.pi * y) by ring]
      ring
    simp [W, hy]
  rw [← mixed_real_val_embedding.integral_map (μ := mixedRealUnitsMeasure)
    (fun y : ℝ => ‖W y‖ ^ 2), mixed_real_units_map,
    integral_withDensity_eq_integral_toReal_smul hm ht, h,
    integral_indicator measurableSet_Ioi, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hr,
    Real.rpow_natCast, div_pow, one_pow]
  ring

end QuadraticTwists.Hilbert.Hecke
