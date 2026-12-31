import Manin.BoundaryCharts
import Mathlib.MeasureTheory.Measure.OpenPos

/-! §6. A positive multiple of the image of the open group measure gives
full support on its compactification. Normalization removes the scale. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {η : X → Y}
    (μ : Measure X) {a : ℝ≥0}

/-- The scale cancels even when the source is zero. -/
theorem peyreProbability_openProbability_eq_map (hη : Measurable η) (ha : 0 < a) :
    peyreProbability (a • μ.map η) = (peyreProbability μ).map η := by
  have ha' : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
  change peyreProbability ((a : ℝ≥0∞) • μ.map η) = _
  simp only [peyreProbability, ProbabilityTheory.cond, Measure.restrict_univ]
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hη MeasurableSet.univ,
    preimage_univ, Measure.map_smul, smul_smul, mul_comm (a : ℝ≥0∞),
    ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inr ha'),
    ENNReal.inv_mul_cancel_right ha' ENNReal.coe_ne_top]

theorem openProbability_null_of_range (a : ℝ≥0) {O : Set Y}
    (hη : Measurable η) (hO : MeasurableSet O) (hr : ∀ x, η x ∈ O) :
    (a • μ.map η) Oᶜ = 0 := by
  rw [Measure.smul_apply, boundary_null_of_full_pushforward hO hη hr
    (rfl : μ.map η = μ.map η), smul_zero]

variable [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [BorelSpace Y]

theorem openProbability_boundary_null (a : ℝ≥0) (hη : Topology.IsOpenEmbedding η) :
    (a • μ.map η) (range η)ᶜ = 0 :=
  openProbability_null_of_range μ a hη.continuous.measurable hη.isOpen_range.measurableSet
    (fun x => mem_range_self x)

variable [μ.IsOpenPosMeasure]

theorem openProbability_isOpenPosMeasure (hη : Continuous η) (hd : DenseRange η) (ha : 0 < a) :
    (a • μ.map η).IsOpenPosMeasure := by
  refine ⟨fun U hU hn => ?_⟩
  rw [Measure.smul_apply, Measure.map_apply hη.measurable hU.measurableSet]
  exact mul_ne_zero (ENNReal.coe_ne_zero.mpr ha.ne')
    ((hU.preimage hη).measure_ne_zero μ (hd.exists_mem_open hU hn))

theorem openProbability_ne_zero [Nonempty X] (hη : Continuous η) (ha : 0 < a) :
    a • μ.map η ≠ 0 := by
  apply Measure.measure_univ_ne_zero.mp
  rw [Measure.smul_apply, Measure.map_apply hη.measurable MeasurableSet.univ, preimage_univ]
  exact mul_ne_zero (ENNReal.coe_ne_zero.mpr ha.ne')
    (isOpen_univ.measure_ne_zero μ univ_nonempty)

theorem peyreProbability_openProbability_isOpenPosMeasure [IsFiniteMeasure μ]
    (hη : Continuous η) (hd : DenseRange η) (ha : 0 < a) :
    (peyreProbability (a • μ.map η)).IsOpenPosMeasure := by
  haveI := openProbability_isOpenPosMeasure μ hη hd ha
  rw [peyreProbability, ProbabilityTheory.cond, Measure.restrict_univ]
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

end Manin
