import Manin.Untwisted
import Manin.VolumeBound

/-! Corollary 6.4. Transport the scalar volume estimates from the boundary
coordinates to the height space by the chosen continuous linear equivalence. -/

namespace Manin

open MeasureTheory Filter Set

variable {D A W E : Type*} [MeasurableSpace D]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : W ≃L[ℝ] E) {ν : Measure D} {u : D → W}

/-- A height ball projects inside a coordinate ball whose radius is independent
of the center. This works even for negative radii. -/
theorem volumeBoxBound_of_coordinates (hb : VolumeBoxBound ν (e ∘ u)) :
    VolumeBoxBound ν u := by
  intro r
  obtain ⟨M, hM, h⟩ := hb (‖e.toContinuousLinearMap‖ * r)
  refine ⟨M, hM, fun t => (measure_mono ?_).trans (h (e t))⟩
  intro x hx
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  rw [Function.comp_apply, ← map_sub]
  exact (e.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

variable [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace W] [OpensMeasurableSpace W]
    [MeasurableSpace E] [BorelSpace E] [Preorder E]
    {y : D → A} {ω : Measure A} {dt : Measure W} {dw : Measure E}

/-- Transport both the test and the integration measure, so there is no additional
Jacobian factor in the main term. -/
theorem untwistedLimit_of_coordinates [Preorder W] (he : Tendsto e atTop atTop)
    (hdt : dt.map e = dw) (hv : UntwistedLimit ν y (e ∘ u) ω dw) :
    UntwistedLimit ν y u ω dt := by
  intro φ g hφ hg hc
  have hcont : Continuous (g ∘ e.symm) := hg.comp e.symm.continuous
  have hcomp : HasCompactSupport (g ∘ e.symm) := hc.comp_homeomorph e.symm.toHomeomorph
  have hmap : (∫ z, (g ∘ e.symm) z ∂dw) = ∫ x, g x ∂dt := by
    rw [← hdt, integral_map_of_stronglyMeasurable e.continuous.measurable hcont.stronglyMeasurable]
    simp only [Function.comp_apply, e.symm_apply_apply]
  have ht := (hv φ (g ∘ e.symm) hφ hcont hcomp).comp he
  rw [hmap] at ht
  simpa only [Function.comp_def, ← map_sub e, e.symm_apply_apply] using ht

/-- In particular the positive direction can be defined by the coordinate order. -/
theorem untwistedLimit_of_lifted_coordinates (hdt : dt.map e = dw)
    (hv : UntwistedLimit ν y (e ∘ u) ω dw) :
    letI : Preorder W := Preorder.lift e
    UntwistedLimit ν y u ω dt := by
  letI : Preorder W := Preorder.lift e
  refine untwistedLimit_of_coordinates e ?_ hdt hv
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (e.symm b)] with w hw
  change e (e.symm b) ≤ e w at hw
  rwa [e.apply_symm_apply] at hw

end Manin
