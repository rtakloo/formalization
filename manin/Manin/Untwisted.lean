import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Clopen

/-! Proposition 3.1 for the trivial character gives its restriction
to any clopen set in the compact adelic space. No restriction on the
lifts of the other height coordinates occurs in this volume statement. -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {Y A W : Type*} [MeasurableSpace Y] [MeasurableSpace A] [TopologicalSpace A]
    [MeasurableSpace W] [NormedAddCommGroup W] [Preorder W]

/-- Only the untwisted limit of Proposition 3.1, for real boundary tests.
Here Y models the restricted adelic product on the open orbit. -/
def UntwistedLimit (ν : Measure Y) (ξ : Y → A) (u : Y → W) (ω : Measure A) (dw : Measure W) :
    Prop :=
  ∀ (φ : A → ℂ) (g : W → ℝ), Continuous φ → Continuous g → HasCompactSupport g →
    Tendsto (fun t => ∫ y, φ (ξ y) * (g (u y - t) : ℂ) ∂ν) atTop
      (𝓝 ((∫ a, φ a ∂ω) * ((∫ w, g w ∂dw : ℝ) : ℂ)))

/-- Test the volume limit against the indicator times φ. Clopenness
makes this an admissible continuous test. -/
theorem untwistedLimit_restrict [OpensMeasurableSpace A] {ν : Measure Y} {ξ : Y → A}
    {u : Y → W} {ω : Measure A} {dw : Measure W} {S : Set A}
    (hv : UntwistedLimit ν ξ u ω dw) (hξ : Measurable ξ) (hs : IsClopen S) :
    UntwistedLimit (ν.restrict (ξ ⁻¹' S)) ξ u (ω.restrict S) dw := by
  intro φ g hφ hg hc
  have h := hv (S.indicator φ) g (hs.continuous_indicator hφ) hg hc
  rw [integral_indicator hs.isClosed.measurableSet] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← integral_indicator (hξ hs.isClosed.measurableSet)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ξ y ∈ S <;> simp [indicator, hy]

end Manin
