import Manin.Smoothing
import Manin.VolumeBound

/-! §4, case (G) of Lemma 4.2. The group average identity for φ = 1,
a bounded periodization and the volume bound imply the smoothed bound. -/

namespace Manin

open MeasureTheory Filter

variable {Y W K P : Type*} [MeasurableSpace Y] [NormedAddCommGroup W] [MeasurableSpace K]

/-- The group average formula for nonnegative tests and φ = 1.
Here μ is the measure of the bump and Ψ denotes its periodization. -/
def GroupAverageIdentity (μ : Measure K) (h : K → P → W) (κ : W → ℝ)
    (ν : Measure Y) (u : Y → W) (Ψ : Y → ℝ) : Prop :=
  ∀ ψ : W → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ w, 0 ≤ ψ w) →
    ∀ t : W, ∃ S : K → ℝ, Integrable S μ ∧
      (∀ᵐ k ∂μ, HasSum (fun x => Real.exp (-κ (h k x)) * ψ (h k x - t)) (S k)) ∧
      (∫ k, S k ∂μ) = ∫ y, Ψ y * ψ (u y - t) ∂ν

variable [MeasurableSpace W] [BorelSpace W] {ν : Measure Y} {u : Y → W}
  {Ψ : Y → ℝ} {R : ℝ}

/-- A bounded measurable factor preserves uniform control of the translated integrals. -/
theorem period_test_bound (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hΨ : Measurable Ψ) (hR : ∀ y, ‖Ψ y‖ ≤ R)
    {ψ : W → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ M : ℝ, ∀ t : W, Integrable (fun y => Ψ y * ψ (u y - t)) ν ∧
      (∫ y, Ψ y * ψ (u y - t) ∂ν) ≤ M := by
  obtain ⟨M, _, hm⟩ := box_test_majorant (ξ := fun _ : Y => ())
    hb hu (φ := fun _ => (1 : ℂ)) continuous_const hψ hc
  refine ⟨|R| * M, fun t => ?_⟩
  obtain ⟨f, hi, hfM, hle⟩ := hm t
  have hdom : ∀ y, ‖Ψ y * ψ (u y - t)‖ ≤ |R| * f y := by
    intro y
    rw [norm_mul]
    exact mul_le_mul ((hR y).trans (le_abs_self R))
      (by simpa only [one_mul, Complex.norm_real] using hle y) (norm_nonneg _) (abs_nonneg R)
  have ht : Measurable (fun y => u y - t) :=
    (continuous_id.sub continuous_const).measurable.comp hu
  have hInt : Integrable (fun y => Ψ y * ψ (u y - t)) ν :=
    (hi.const_mul |R|).mono' (hΨ.mul (hψ.measurable.comp ht)).aestronglyMeasurable
      (Eventually.of_forall hdom)
  refine ⟨hInt, (integral_mono hInt (hi.const_mul |R|)
    (fun y => (le_abs_self _).trans (hdom y))).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hfM (abs_nonneg R)

theorem smoothedBound_of_groupAverage {μ : Measure K} {h : K → P → W} {κ : W → ℝ}
    (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hΨ : Measurable Ψ) (hR : ∀ y, ‖Ψ y‖ ≤ R)
    (ha : GroupAverageIdentity μ h κ ν u Ψ) : SmoothedBound μ h κ := by
  intro ψ hψ hc hnn
  obtain ⟨M, hM⟩ := period_test_bound hb hu hΨ hR hψ hc
  refine ⟨M, fun t => ?_⟩
  obtain ⟨S, hi, hs, heq⟩ := ha ψ hψ hc hnn t
  exact ⟨S, hi, heq.trans_le (hM t).2, hs⟩

end Manin
