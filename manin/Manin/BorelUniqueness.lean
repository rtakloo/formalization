import Manin.MeasureOperator
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Group.Bounded

/-! §3, (3.5). Compactly supported continuous tests determine a weighted
pushforward on Borel sets. Both errors are controlled by a single
approximation with respect to the sum of the dominating measures. -/

namespace Manin

open MeasureTheory Filter
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [WeaklyLocallyCompactSpace W] [SigmaCompactSpace W]

theorem exists_compact_indicator_approx_pair (μ ν : Measure W)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set W} (hs : MeasurableSet s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : W →ᵇ ℂ, HasCompactSupport f ∧
      (∫ x, ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖ ∂μ) +
      (∫ x, ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖ ∂ν) ≤ ε := by
  let a := s.indicator (fun _ => (1 : ℂ))
  have ha : Integrable a (μ + ν) := (integrable_const _).indicator hs
  obtain ⟨g, hk, he, hg, hi⟩ := ha.exists_hasCompactSupport_integral_sub_le hε
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hg
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC, hk, ?_⟩
  have herr : Integrable (fun x => ‖g x - a x‖) (μ + ν) := (hi.sub ha).norm
  change (∫ x, ‖g x - a x‖ ∂μ) + (∫ x, ‖g x - a x‖ ∂ν) ≤ ε
  rw [← integral_add_measure herr.left_of_add_measure herr.right_of_add_measure]
  refine le_trans (le_of_eq ?_) he
  exact integral_congr_ae (Eventually.of_forall fun x => norm_sub_rev _ _)

theorem boxMeasure_eq_of_compact_tests {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {u : Y → W} {v : Z → W} {χ : Y → ℂ} {ξ : Z → ℂ}
    (hu : Measurable u) (hv : Measurable v) (hχ : Integrable χ μ) (hξ : Integrable ξ ν)
    (h : ∀ ψ : W → ℂ, Continuous ψ → HasCompactSupport ψ →
      (∫ y, χ y * ψ (u y) ∂μ) = ∫ z, ξ z * ψ (v z) ∂ν) :
    boxMeasure μ u χ = boxMeasure ν v ξ := by
  letI := isFiniteMeasure_boxDom (u := u) hχ
  letI := isFiniteMeasure_boxDom (u := v) hξ
  apply VectorMeasure.ext
  intro s hs
  by_contra hne
  have hp := dist_pos.mpr hne
  obtain ⟨f, hk, he⟩ := exists_compact_indicator_approx_pair
    (boxDom μ u χ) (boxDom ν v ξ) hs (half_pos hp)
  have hab := dist_triangle (boxMeasure μ u χ s)
    (∫ y, χ y * f (u y) ∂μ) (boxMeasure ν v ξ s)
  refine not_le.mpr (half_lt_self hp) (hab.trans ((add_le_add ?_ ?_).trans he))
  · rw [dist_eq_norm]
    exact norm_boxMeasure_sub_le hu hχ hs f
  · rw [h f f.continuous hk, dist_comm, dist_eq_norm]
    exact norm_boxMeasure_sub_le hv hξ hs f

end Manin
