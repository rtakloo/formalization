import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Corollary 6.4. Full support of the normalized product measure and of
its rescaling by the total mass. -/

namespace Manin

open MeasureTheory
open scoped NNReal ENNReal

variable {ι : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [∀ v, OpensMeasurableSpace (Y v)] (m : ∀ v, Measure (Y v))
    [∀ v, IsProbabilityMeasure (m v)] [∀ v, (m v).IsOpenPosMeasure]

/-- Every nonempty open set contains a positive-mass finite-coordinate cylinder. -/
theorem isOpenPosMeasure_infinitePi : (Measure.infinitePi m).IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x, hx⟩
  obtain ⟨s, V, hV, hs⟩ := isOpen_pi_iff.mp hU x hx
  intro hzero
  have hsmall := measure_mono_null hs hzero
  rw [Measure.infinitePi_pi m (fun i hi => (hV i hi).1.measurableSet)] at hsmall
  refine (Finset.prod_ne_zero_iff.mpr ?_) hsmall
  exact fun i hi => (hV i hi).1.measure_ne_zero (m i) ⟨x i, (hV i hi).2⟩

/-- A positive total mass preserves full support. -/
theorem isOpenPosMeasure_smul_infinitePi {M : ℝ≥0} (hM : 0 < M) :
    (M • Measure.infinitePi m).IsOpenPosMeasure := by
  letI := isOpenPosMeasure_infinitePi m
  constructor
  intro U hU hx
  rw [Measure.coe_nnreal_smul_apply]
  exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hM.ne') (hU.measure_ne_zero _ hx)

end Manin
