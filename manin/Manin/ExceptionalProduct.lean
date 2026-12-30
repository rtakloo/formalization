import Manin.Majorant
import Manin.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel

/-! §3, Lemma 3.3. A finite measure of exceptional shifts preserves translated
ball bounds. Adjoining integrable exceptional weights acts by convolution. -/

namespace Manin

open MeasureTheory Filter Set
open scoped ENNReal BoundedContinuousFunction

variable {W Y Z : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableAdd₂ W] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y}
    [SFinite μ] {ν : Measure Z} {u : Y → W} {v : Z → W}

/-- Every fiber over the second variable is a translate with unchanged radius. -/
theorem volumeBoxBound_prod_add [IsFiniteMeasure ν] (hu : Measurable u) (hv : Measurable v)
    (hb : VolumeBoxBound μ u) :
    VolumeBoxBound (μ.prod ν) (fun p => u p.1 + v p.2) := by
  intro r
  obtain ⟨M, hM, h⟩ := hb r
  refine ⟨M * ν univ, ENNReal.mul_ne_top hM (measure_ne_top _ _), fun t => ?_⟩
  have hs : MeasurableSet ((fun p : Y × Z => u p.1 + v p.2) ⁻¹' Metric.closedBall t r) :=
    ((hu.comp measurable_fst).add (hv.comp measurable_snd)) measurableSet_closedBall
  rw [Measure.prod_apply_symm hs]
  refine (lintegral_mono (g := fun _ => M) ?_).trans_eq (lintegral_const M)
  intro z
  refine (measure_mono ?_).trans (h (t - v z))
  intro y hy
  change u y + v z ∈ Metric.closedBall t r at hy
  change u y ∈ Metric.closedBall (t - v z) r
  rwa [Metric.mem_closedBall, dist_eq_norm, show u y - (t - v z) = u y + v z - t by abel,
    ← dist_eq_norm, ← Metric.mem_closedBall]

variable [SFinite ν] {ψ : W → ℂ} {ξ : Y → ℂ} {χ : Z → ℂ}

/-- Integrability follows from the translated majorant for the norm of the
test and the integrability of the exceptional weight. -/
theorem integrable_exceptional_product (hu : Measurable u) (hv : Measurable v)
    (hb : TranslatedMajorants μ u) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hξ : Measurable ξ) (hn : ∀ y, ‖ξ y‖ ≤ 1) (hm : Measurable χ) (hχ : Integrable χ ν)
    (t : W) :
    Integrable (fun p : Y × Z => ξ p.1 * χ p.2 * ψ (u p.1 + v p.2 - t)) (μ.prod ν) := by
  let H : Y × Z → ℂ := fun p => ξ p.1 * χ p.2 * ψ (u p.1 + v p.2 - t)
  have ht : Measurable (fun p : Y × Z => u p.1 + v p.2 - t) :=
    (continuous_id.sub continuous_const).measurable.comp
      ((hu.comp measurable_fst).add (hv.comp measurable_snd))
  have hH : Measurable H :=
    ((hξ.comp measurable_fst).mul (hm.comp measurable_snd)).mul (hψ.measurable.comp ht)
  obtain ⟨M, hM⟩ := hb (fun x => ‖ψ x‖) hψ.norm
    (hk.comp_left (g := fun z : ℂ => ‖z‖) norm_zero) (fun _ => norm_nonneg _)
  have hbound (z : Z) (y : Y) : ‖H (y, z)‖ ≤ ‖χ z‖ * ‖ψ (u y - (t - v z))‖ := by
    dsimp only [H]
    rw [show u y + v z - t = u y - (t - v z) by abel, mul_assoc, norm_mul, norm_mul]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hn y)
  apply (integrable_prod_iff' hH.aestronglyMeasurable).mpr
  constructor
  · refine Eventually.of_forall fun z => ?_
    exact ((hM (t - v z)).1.const_mul ‖χ z‖).mono'
      (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (hbound z))
  · apply (hχ.norm.mul_const M).mono' hH.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    refine (norm_integral_le_of_norm_le ((hM (t - v z)).1.const_mul ‖χ z‖)
      (Eventually.of_forall fun y => ?_)).trans ?_
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound z y
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM (t - v z)).2 (norm_nonneg _)

/-- Recenter at the exceptional shift before applying the box operator. -/
theorem integral_exceptional_product (hu : Measurable u) (hv : Measurable v)
    (hb : TranslatedMajorants μ u) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hξ : Measurable ξ) (hn : ∀ y, ‖ξ y‖ ≤ 1) (hm : Measurable χ) (hχ : Integrable χ ν)
    {F : W →ᵇ ℂ} (hF : ∀ t, F t = ∫ y, ξ y * ψ (u y - t) ∂μ) (t : W) :
    (∫ p : Y × Z, ξ p.1 * χ p.2 * ψ (u p.1 + v p.2 - t) ∂μ.prod ν) =
      boxOperator hv hχ F t := by
  rw [integral_prod_symm _ (integrable_exceptional_product hu hv hb hψ hk hξ hn hm hχ t),
    boxOperator_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [hF, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [show u y + v z - t = u y - (t - v z) by abel, mul_assoc, mul_left_comm]

end Manin
