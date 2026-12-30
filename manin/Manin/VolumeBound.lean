import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §4, p. 29. Uniform mass bounds on translated balls control the
comparison integrals, also after restriction to the Brauer set. -/

namespace Manin

open MeasureTheory Set Filter
open scoped ENNReal

variable {Y W : Type*} [MeasurableSpace Y] [NormedAddCommGroup W]

/-- Each fixed radius admits a finite volume bound independent of the center. -/
def VolumeBoxBound (ν : Measure Y) (u : Y → W) : Prop :=
  ∀ r : ℝ, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t, ν (u ⁻¹' Metric.closedBall t r) ≤ M

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]
  [MeasurableSpace W] [BorelSpace W] {ν : Measure Y} {u : Y → W} {ξ : Y → A}

/-- A single bound controls the integrals of all the positive majorants. -/
theorem box_test_majorant (hb : VolumeBoxBound ν u) (hu : Measurable u)
    {φ : A → ℂ} {g : W → ℝ} (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : W, ∃ f : Y → ℝ, Integrable f ν ∧
      (∫ y, f y ∂ν) ≤ M ∧ ∀ y, ‖φ (ξ y) * (g (u y - t) : ℂ)‖ ≤ f y := by
  have hK : IsCompact (tsupport g) := hc
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨U, hU⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn
    ((hφ.comp continuous_fst).mul (Complex.continuous_ofReal.comp (hg.comp continuous_snd))).continuousOn
  obtain ⟨M, hM, hvol⟩ := hb r
  refine ⟨M.toReal * |U|, mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _), fun t => ?_⟩
  let T := u ⁻¹' Metric.closedBall t r
  have hT : MeasurableSet T := hu measurableSet_closedBall
  refine ⟨T.indicator (fun _ => |U|), ?_, ?_, ?_⟩
  · exact (integrable_indicator_iff hT).mpr
      (integrableOn_const.mpr (Or.inr ((hvol t).trans_lt hM.lt_top)))
  · rw [integral_indicator_const _ hT, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM (hvol t)) (abs_nonneg _)
  · intro y
    by_cases h : g (u y - t) = 0
    · simp [h, Set.indicator_nonneg (fun _ _ => abs_nonneg U)]
    have hy : u y - t ∈ tsupport g := subset_closure h
    have hyT : y ∈ T := by
      change u y ∈ Metric.closedBall t r
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hr _ hy
    rw [Set.indicator_of_mem hyT]
    exact (hU (ξ y, u y - t) ⟨mem_univ _, hy⟩).trans (le_abs_self U)

variable [MeasurableSpace A] [OpensMeasurableSpace A]

theorem integrable_box_test (hb : VolumeBoxBound ν u) (hξ : Measurable ξ) (hu : Measurable u)
    {φ : A → ℂ} {g : W → ℝ} (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) (t : W) :
    Integrable (fun y => φ (ξ y) * (g (u y - t) : ℂ)) ν := by
  obtain ⟨_, _, hm⟩ := box_test_majorant (ξ := ξ) hb hu hφ hg hc
  obtain ⟨f, hi, _, hle⟩ := hm t
  have ht : Measurable (fun y => u y - t) :=
    (continuous_id.sub continuous_const).measurable.comp hu
  exact hi.mono' ((hφ.measurable.comp hξ).mul
    (Complex.continuous_ofReal.measurable.comp (hg.measurable.comp ht))).aestronglyMeasurable
      (Eventually.of_forall hle)

/-- The same bound works for every restriction and every center. -/
theorem norm_integral_box_test_le (hb : VolumeBoxBound ν u) (hξ : Measurable ξ) (hu : Measurable u)
    {φ : A → ℂ} {g : W → ℝ} (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : W) (S : Set Y),
      ‖∫ y in S, φ (ξ y) * (g (u y - t) : ℂ) ∂ν‖ ≤ M := by
  obtain ⟨M, hM, hm⟩ := box_test_majorant (ξ := ξ) hb hu hφ hg hc
  refine ⟨M, hM, fun t S => ?_⟩
  obtain ⟨f, hi, hbound, hle⟩ := hm t
  have ht := (integrable_box_test hb hξ hu hφ hg hc t).norm
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral ht (Eventually.of_forall fun _ => norm_nonneg _)).trans
      ((integral_mono ht hi hle).trans hbound))

end Manin
