import Manin.VolumeBound
import Mathlib.Topology.UrysohnsLemma

/-! §3, Lemma 3.3. Uniform bounds for nonnegative translated tests
control the volumes of translated balls and all bounded twists. -/

namespace Manin

open Filter MeasureTheory Set
open scoped ENNReal

variable {W Y : Type*} [NormedAddCommGroup W] [MeasurableSpace Y]

/-- Each fixed nonnegative compactly supported test has an integral
bound independent of the center. -/
def TranslatedMajorants (μ : Measure Y) (u : Y → W) : Prop :=
  ∀ f : W → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    ∃ M : ℝ, ∀ t : W, Integrable (fun y => f (u y - t)) μ ∧
      (∫ y, f (u y - t) ∂μ) ≤ M

variable [MeasurableSpace W] [BorelSpace W] {μ : Measure Y} {u : Y → W}

/-- Use an extended nonnegative integral to bound the volume before
any finiteness statement for the translated ball is available. -/
theorem volumeBoxBound_of_majorants [ProperSpace W] (hu : Measurable u)
    (hb : TranslatedMajorants μ u) : VolumeBoxBound μ u := by
  intro r
  obtain ⟨f, hf, _, hk, hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : W) r) isClosed_empty (disjoint_empty _)
  obtain ⟨M, hM⟩ := hb f f.continuous hk (fun x => (hn x).1)
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, fun t => ?_⟩
  obtain ⟨hi, hle⟩ := hM t
  have hs : MeasurableSet (u ⁻¹' Metric.closedBall t r) := hu measurableSet_closedBall
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => (hn _).1),
    ← lintegral_indicator_one hs]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ u ⁻¹' Metric.closedBall t r
  · have hm : u y - t ∈ Metric.closedBall (0 : W) r := by
      simpa only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero] using hy
    simp only [indicator_of_mem hy, Pi.one_apply, show f (u y - t) = 1 from hf hm,
      ENNReal.ofReal_one, le_refl]
  · rw [indicator_of_not_mem hy]
    exact bot_le

/-- The test norm is a single nonnegative majorant, including for
non-unitary twists of modulus at most one. -/
theorem twisted_test_of_majorants (hu : Measurable u) (hb : TranslatedMajorants μ u)
    {ψ : W → ℂ} {ξ : Y → ℂ} (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hξ : Measurable ξ) (hn : ∀ y, ‖ξ y‖ ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : W, Integrable (fun y => ξ y * ψ (u y - t)) μ ∧
      ‖∫ y, ξ y * ψ (u y - t) ∂μ‖ ≤ M := by
  obtain ⟨M, hM⟩ := hb (fun x => ‖ψ x‖) hψ.norm
    (hk.comp_left (g := fun z : ℂ => ‖z‖) norm_zero) (fun _ => norm_nonneg _)
  refine ⟨M, (integral_nonneg fun _ => norm_nonneg _).trans (hM 0).2, fun t => ?_⟩
  have ht : Measurable (fun y => u y - t) :=
    (continuous_id.sub continuous_const).measurable.comp hu
  have hbound : ∀ᵐ y ∂μ, ‖ξ y * ψ (u y - t)‖ ≤ ‖ψ (u y - t)‖ := by
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hn y)
  exact ⟨(hM t).1.mono' (hξ.mul (hψ.measurable.comp ht)).aestronglyMeasurable hbound,
    (norm_integral_le_of_norm_le (hM t).1 hbound).trans (hM t).2⟩

end Manin
