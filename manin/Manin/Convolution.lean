import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! §3. Regularization on the center of a translated test. A finite
weighted local measure translates by minus the local height. -/

namespace Manin

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {W Y : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Y] {μ : Measure Y} {u : Y → W} {χ : Y → ℂ}
    (hu : Measurable u) (hχ : Integrable χ μ)

omit [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Y] in
theorem norm_shifted_box (χ : Y → ℂ) (u : Y → W) (F : W →ᵇ ℂ) (t : W) (y : Y) :
    ‖χ y * F (t - u y)‖ ≤ ‖χ y‖ * ‖F‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)

include hu hχ in
theorem integrable_shifted_box (F : W →ᵇ ℂ) (t : W) :
    Integrable (fun y => χ y * F (t - u y)) μ := by
  refine (hχ.norm.mul_const ‖F‖).mono' ?_ (Eventually.of_forall (norm_shifted_box χ u F t))
  exact hχ.aestronglyMeasurable.mul
    ((F.continuous.measurable.comp (((continuous_const (y := t)).sub continuous_id).measurable.comp hu)).aestronglyMeasurable)

include hu hχ in
theorem continuous_shifted_box (F : W →ᵇ ℂ) :
    Continuous (fun t => ∫ y, χ y * F (t - u y) ∂μ) := by
  exact continuous_of_dominated
    (fun t => (integrable_shifted_box hu hχ F t).aestronglyMeasurable)
    (fun t => Eventually.of_forall (norm_shifted_box χ u F t)) (hχ.norm.mul_const ‖F‖)
    (Eventually.of_forall fun _ =>
      continuous_const.mul (F.continuous.comp (continuous_id.sub continuous_const)))

include hχ in
omit [MeasurableSpace W] [BorelSpace W] in
theorem norm_integral_shifted_box (u : Y → W) (F : W →ᵇ ℂ) (t : W) :
    ‖∫ y, χ y * F (t - u y) ∂μ‖ ≤ (∫ y, ‖χ y‖ ∂μ) * ‖F‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hχ.norm.mul_const ‖F‖)
    (Eventually.of_forall (norm_shifted_box χ u F t))

noncomputable def boxOperator : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun F => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t => ∫ y, χ y * F (t - u y) ∂μ) (continuous_shifted_box hu hχ F)
        _ (norm_integral_shifted_box hχ u F)
      map_add' := by
        intro F G
        ext t
        change (∫ y, χ y * (F (t - u y) + G (t - u y)) ∂μ) =
          (∫ y, χ y * F (t - u y) ∂μ) + ∫ y, χ y * G (t - u y) ∂μ
        simp_rw [mul_add]
        exact integral_add (integrable_shifted_box hu hχ F t) (integrable_shifted_box hu hχ G t)
      map_smul' := by
        intro z F
        ext t
        change (∫ y, χ y * (z * F (t - u y)) ∂μ) =
          z * ∫ y, χ y * F (t - u y) ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _) }
    (∫ y, ‖χ y‖ ∂μ) (fun F => BoundedContinuousFunction.norm_le_of_nonempty.mpr
      (norm_integral_shifted_box hχ u F))

theorem boxOperator_apply (F : W →ᵇ ℂ) (t : W) :
    boxOperator hu hχ F t = ∫ y, χ y * F (t - u y) ∂μ := rfl

theorem norm_boxOperator_le : ‖boxOperator hu hχ‖ ≤ ∫ y, ‖χ y‖ ∂μ := by
  exact ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
    fun F => BoundedContinuousFunction.norm_le_of_nonempty.mpr (norm_integral_shifted_box hχ u F)

theorem boxOperator_mass (t : W) : boxOperator hu hχ 1 t = ∫ y, χ y ∂μ := by
  simp [boxOperator_apply]

end Manin
