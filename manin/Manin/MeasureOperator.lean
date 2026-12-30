import Manin.Convolution
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! §3, Lemma 3.3, Step 2. A local weighted pushforward and the finite
positive measure controlling the error of indicator approximations. -/

namespace Manin

open MeasureTheory Filter
open scoped BoundedContinuousFunction

variable {W Y : Type*} [MeasurableSpace W] [MeasurableSpace Y]

noncomputable def boxMeasure (μ : Measure Y) (u : Y → W) (χ : Y → ℂ) : ComplexMeasure W :=
  (μ.withDensityᵥ χ).map u

noncomputable def boxDom (μ : Measure Y) (u : Y → W) (χ : Y → ℂ) : Measure W :=
  (μ.withDensity fun y => ENNReal.ofReal ‖χ y‖).map u

variable {μ : Measure Y} {u : Y → W} {χ : Y → ℂ} {s : Set W}

theorem boxMeasure_apply (hu : Measurable u) (hχ : Integrable χ μ) (hs : MeasurableSet s) :
    boxMeasure μ u χ s = ∫ y, χ y * s.indicator (fun _ => (1 : ℂ)) (u y) ∂μ := by
  rw [boxMeasure, VectorMeasure.map_apply _ hu hs, withDensityᵥ_apply hχ (hu hs),
    ← integral_indicator (hu hs)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : u y ∈ s <;> simp [Set.indicator, hy]

theorem isFiniteMeasure_boxDom (hχ : Integrable χ μ) :
    IsFiniteMeasure (boxDom μ u χ) := by
  letI : IsFiniteMeasure (μ.withDensity fun y => ENNReal.ofReal ‖χ y‖) :=
    isFiniteMeasure_withDensity_ofReal hχ.norm.2
  unfold boxDom
  infer_instance

theorem integral_boxDom (hu : Measurable u) (hχ : Integrable χ μ)
    {g : W → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂boxDom μ u χ) = ∫ y, ‖χ y‖ * g (u y) ∂μ := by
  rw [boxDom, integral_map hu.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hχ.norm.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]

variable [NormedAddCommGroup W] [BorelSpace W]

theorem integrable_box_test_mul (hu : Measurable u) (hχ : Integrable χ μ) (f : W →ᵇ ℂ) :
    Integrable (fun y => χ y * f (u y)) μ := by
  refine (hχ.norm.mul_const ‖f‖).mono'
    (hχ.aestronglyMeasurable.mul (f.continuous.measurable.comp hu).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

theorem norm_boxMeasure_sub_le (hu : Measurable u) (hχ : Integrable χ μ)
    (hs : MeasurableSet s) (f : W →ᵇ ℂ) :
    ‖boxMeasure μ u χ s - ∫ y, χ y * f (u y) ∂μ‖ ≤
      ∫ x, ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖ ∂boxDom μ u χ := by
  have hi : Integrable (fun y => χ y * s.indicator (fun _ => (1 : ℂ)) (u y)) μ := by
    refine (hχ.indicator (hu hs)).congr (Eventually.of_forall fun y => ?_)
    by_cases hy : u y ∈ s <;> simp [Set.indicator, hy]
  have hg : Measurable (fun x => ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖) :=
    (f.continuous.measurable.sub (measurable_const.indicator hs)).norm
  rw [boxMeasure_apply hu hχ hs, norm_sub_rev, ← integral_sub (integrable_box_test_mul hu hχ f) hi,
    integral_boxDom hu hχ hg]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [← mul_sub, norm_mul]

end Manin
