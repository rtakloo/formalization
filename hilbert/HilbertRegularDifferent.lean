import HilbertCanonicalHaar
import HilbertPacketPullback

/-! A regular witness for the measure normalization used in WW.
The same measure works for every enlargement of the exceptional set,
and its product is invariant under reflection of the first coordinate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar pairSigma pairInv

set_option maxHeartbeats 1300000 in
theorem regular_different :
    let d := localExponent (differentIdeal ℤ (𝓞 F))
    let c := differentScale d
    ∃ E : Finset P, (∀ w ∉ E, d w = 0) ∧
      (∏ w ∈ E, w.maximalIdeal.asIdeal ^ d w) = differentIdeal ℤ (𝓞 F) ∧
      ∃ μ : Measure A, μ.IsAddHaarMeasure ∧ μ.Regular ∧ SigmaFinite μ ∧
        μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ ∧
        MeasurePreserving (reflectPlane (F:=F)) (μ.prod μ) (μ.prod μ) ∧
        ∀ T : Finset P, E ⊆ T → (μ (stdBox F) = ∏ w ∈ T, c w) ∧
          MeasurePreserving (adeleProj T)
            ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (weightedHaar c T) := by
  intro d c
  letI := adelic_local F
  letI := adelic_sigma F
  obtain ⟨E,hz,he⟩ := ideal_places (trace_different_nonzero F)
  have hf (w) : c w ≠ ∞ := ((different_range d w).2.trans_lt ENNReal.one_lt_top).ne
  have hp (w) : c w ≠ 0 := (different_range d w).1
  have hu (w) (hw : w ∉ E) : c w = 1 := by simp [c,d,differentScale,hz w hw]
  let C := ∏ w ∈ E, c w
  let ν : Measure A := Measure.addHaar
  haveI : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  haveI : ν.Regular := by unfold ν; infer_instance
  obtain ⟨hb,ht⟩ := box_positive F ν
  let α := C * (ν (stdBox F))⁻¹
  have h0 : α ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr (fun w _ => hp w)) (ENNReal.inv_ne_zero.mpr ht)
  have h1 : α ≠ ∞ := ENNReal.mul_ne_top (ENNReal.prod_ne_top (fun w _ => hf w)) (ENNReal.inv_ne_top.mpr hb)
  let μ := α • ν
  haveI : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul ν h0 h1
  haveI : μ.Regular := Measure.Regular.smul h1
  have hm : μ (stdBox F) = C := by
    unfold μ α
    rw [Measure.smul_apply,smul_eq_mul,mul_assoc,ENNReal.inv_mul_cancel hb ht,mul_one]
  refine ⟨E,hz,he,μ,inferInstance,inferInstance,inferInstance,?_,plane_reflect μ,?_⟩
  · rw [hm]
    exact (different_volume d E).trans (by unfold d; rw [he])
  intro T hT
  exact ⟨hm.trans (prod_subset hT (fun w _ => hu w)),weighted_factor μ c E T hT hu hf hp hm⟩

end QuadraticTwists.Hilbert.Hecke
