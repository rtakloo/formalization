import Manin.VolumeBound
import Manin.Untwisted
import Manin.StageBase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Corollary 6.4. Apply the untwisted volume limit to the scalar
tests. The base measure ν on the group already includes inverse height. -/

namespace Manin
open MeasureTheory Filter Set Topology
open scoped NNReal

variable {D W : Type*} [MeasurableSpace D] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {ν : Measure D} {u : D → W} {ψ : W → ℝ}

/-- The translated real window is nonnegative in the averaging argument. -/
noncomputable def nilWindow (ν : Measure D) (u : D → W) (ψ : W → ℝ) (t : W) : Measure D :=
  ν.withDensity (fun g => ENNReal.ofReal (ψ (u g - t)))

theorem nil_window_integrable (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) (t : W) :
    Integrable (fun g => ψ (u g - t)) ν := by
  have h := (integrable_box_test (ξ := fun _ => ()) (φ := fun _ => (1:ℂ))
    hb measurable_const hu continuous_const hc hs t).re
  simpa using h

theorem nil_window_finite (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) (t : W) :
    IsFiniteMeasure (nilWindow ν u ψ t) :=
  isFiniteMeasure_withDensity_ofReal (nil_window_integrable hb hu hc hs t).2

theorem nil_window_integral (hu : Measurable u) (hc : Continuous ψ) (hn : ∀ w, 0 ≤ ψ w)
    (t : W) (F : D → ℂ) :
    (∫ g, F g ∂nilWindow ν u ψ t) = ∫ g, F g * (ψ (u g - t) : ℂ) ∂ν := by
  have hm : Measurable (fun g => ψ (u g - t)) :=
    hc.measurable.comp ((continuous_id.sub continuous_const).measurable.comp hu)
  rw [nilWindow, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _), Complex.real_smul, mul_comm (↑(ψ _) : ℂ)]

variable {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)]
    [∀ v, TopologicalSpace (Y v)] (m : ∀ v, Measure (Y v))
    [∀ v, IsProbabilityMeasure (m v)] {y : D → (∀ v, Y v)}
    [Preorder W] {dw : Measure W} {M : ℝ≥0}

theorem nil_scalar_of_volume (hu : Measurable u) (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) (hn : ∀ w, 0 ≤ ψ w)
    (hv : UntwistedLimit ν y u (M • Measure.infinitePi m) dw) :
    0 ≤ (M : ℝ) * (∫ w, ψ w ∂dw) ∧
    ScalarStageTests m y (nilWindow ν u ψ) atTop ((M : ℝ) * (∫ w, ψ w ∂dw)) := by
  refine ⟨mul_nonneg M.coe_nonneg (integral_nonneg hn), ?_⟩
  intro φ _ hφ _
  have ht := hv φ ψ hφ hc hs
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    mul_assoc, mul_comm (∫ a, φ a ∂Measure.infinitePi m), ← mul_assoc, ← Complex.ofReal_mul] at ht
  exact ht.congr' (Eventually.of_forall fun t => (nil_window_integral hu hc hn t _).symm)

end Manin
