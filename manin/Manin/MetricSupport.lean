import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! §4, p. 30. Transfer the ambient measure properties used in the closure
argument through a positive continuous metric density. In the application
the density is exp(−κ(m(x))). -/

namespace Manin

open MeasureTheory Filter

variable {A : Type*} [MeasurableSpace A]

/-- Changing the metric and restricting to the Brauer set commute. -/
theorem restrict_metricDensity (ω : Measure A) (f : A → ℝ) {S : Set A} (hs : MeasurableSet S) :
    (ω.withDensity (fun x => ENNReal.ofReal (f x))).restrict S =
      (ω.restrict S).withDensity (fun x => ENNReal.ofReal (f x)) :=
  restrict_withDensity hs _

variable [TopologicalSpace A] [OpensMeasurableSpace A]

/-- Positivity of the density gives absolute continuity in the direction
needed for preserving positive mass on every nonempty open set. -/
theorem openPos_of_metricDensity (ω : Measure A) [ω.IsOpenPosMeasure] {f : A → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    (ω.withDensity (fun x => ENNReal.ofReal (f x))).IsOpenPosMeasure := by
  have h : ω ≪ ω.withDensity (fun x => ENNReal.ofReal (f x)) :=
    withDensity_absolutelyContinuous' hf.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  exact h.isOpenPosMeasure

/-- Compactness makes the continuous density integrable for a finite measure. -/
theorem finite_metricDensity [CompactSpace A] (ω : Measure A) [IsFiniteMeasure ω]
    {f : A → ℝ} (hf : Continuous f) :
    IsFiniteMeasure (ω.withDensity (fun x => ENNReal.ofReal (f x))) := by
  have hi : Integrable f ω := hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact
  exact isFiniteMeasure_withDensity_ofReal hi.2

end Manin
