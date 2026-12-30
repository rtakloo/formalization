import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Basic

/-! Lemma 3.3, Step 2. Approximate a measurable indicator by a continuous
function in the unit ball, simultaneously for two finite measures. -/

namespace Manin

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

/-- Project a real L¹ approximant onto the closed unit interval.
The projection fixes both values of the indicator and contracts distances. -/
theorem exists_indicator_approx (ν : Measure W) [IsFiniteMeasure ν]
    {s : Set W} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : W →ᵇ ℂ, ‖f‖ ≤ 1 ∧
      (∫ x, ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖ ∂ν) ≤ ε := by
  let u := s.indicator (fun _ => (1 : ℝ))
  have hu : Integrable u ν := (integrable_const _).indicator hs
  obtain ⟨g, hg, hgi⟩ := hu.exists_boundedContinuous_integral_sub_le hε
  let p := projIcc (0 : ℝ) 1 zero_le_one
  let F (x : W) : ℂ := ((p (g x) : ℝ) : ℂ)
  have hc : Continuous F :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp g.continuous))
  have hb (x : W) : ‖F x‖ ≤ 1 := by
    rw [show F x = ((p (g x) : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (p (g x)).property.1]
    exact (p (g x)).property.2
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hc 1 hb,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc zero_le_one hb, ?_⟩
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hu.sub hgi).norm (Eventually.of_forall fun x => ?_)) hg
  have hux : u x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ s <;> simp [u, hx]
  have hcx : s.indicator (fun _ => (1 : ℂ)) x = (u x : ℂ) := by
    by_cases hx : x ∈ s <;> simp [u, hx]
  change ‖F x - s.indicator (fun _ => (1 : ℂ)) x‖ ≤ ‖u x - g x‖
  unfold F
  rw [hcx, norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  simpa only [p, projIcc_of_mem zero_le_one hux] using
    (abs_projIcc_sub_projIcc (c := u x) (d := g x) (show (0 : ℝ) ≤ 1 from zero_le_one))

/-- A single function controls both errors by approximation for the sum measure. -/
theorem exists_indicator_approx_pair (ν μ : Measure W) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {s : Set W} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : W →ᵇ ℂ, ‖f‖ ≤ 1 ∧
      (∫ x, ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖ ∂ν) ≤ ε ∧
      (∫ x, ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖ ∂μ) ≤ ε := by
  obtain ⟨f, hf, he⟩ := exists_indicator_approx (ν + μ) hs hε
  have hi (ρ : Measure W) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const (1 : ℝ)).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (f.norm_coe_le_norm x).trans hf)
  have herr (ρ : Measure W) [IsFiniteMeasure ρ] :
      Integrable (fun x => ‖f x - s.indicator (fun _ => (1 : ℂ)) x‖) ρ :=
    ((hi ρ).sub ((integrable_const _).indicator hs)).norm
  rw [integral_add_measure (herr ν) (herr μ)] at he
  exact ⟨f, hf, (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)).trans he,
    (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans he⟩

end Manin
