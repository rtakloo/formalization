import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-! Theorem 10.1, Step 1. Compactly supported real tests detect tightness
at a probability measure. Only the limiting law needs inner regularity. -/

namespace Manin

open MeasureTheory Set

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z]

theorem big_local_bump [LocallyCompactSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    [Measure.InnerRegularCompactLTTop P] {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Z → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      1 - ε < ∫ z, f z ∂P := by
  obtain ⟨K,_,hk,hk'⟩ := MeasurableSet.univ.exists_isCompact_diff_lt
    (measure_ne_top P univ) (ENNReal.ofReal_pos.mpr hε).ne'
  rw [← compl_eq_univ_diff] at hk'
  have hsmall := (ENNReal.toReal_lt_toReal (measure_ne_top P Kᶜ) ENNReal.ofReal_ne_top).mpr hk'
  rw [ENNReal.toReal_ofReal hε.le] at hsmall
  change P.real Kᶜ < ε at hsmall
  rw [measureReal_compl hk.isClosed.measurableSet,measureReal_univ_eq_one] at hsmall
  obtain ⟨f,hf,_,hc,hb⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty
    (disjoint_empty K)
  refine ⟨f,f.continuous,hc,hb,lt_of_lt_of_le (by linarith : 1 - ε < P.real K) ?_⟩
  rw [← integral_indicator_one hk.isClosed.measurableSet]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hk.isClosed.measurableSet)
    (f.continuous.integrable_of_hasCompactSupport hc)
  intro z
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
    exact le_of_eq (hf hz).symm
  · rw [indicator_of_not_mem hz]
    exact (hb z).1

theorem big_bump_capture (Q : Measure Z) [IsProbabilityMeasure Q]
    {f : Z → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hb : ∀ z, f z ≤ 1) {ε : ℝ} (h : 1 - ε < ∫ z, f z ∂Q) :
    Q.real (tsupport f)ᶜ ≤ ε := by
  have hm : MeasurableSet (tsupport f) := (show IsCompact (tsupport f) from hc).isClosed.measurableSet
  have hu : (∫ z, f z ∂Q) ≤ Q.real (tsupport f) := by
    rw [← integral_indicator_one hm]
    apply integral_mono (hf.integrable_of_hasCompactSupport hc)
      ((integrable_const (1 : ℝ)).indicator hm)
    intro z
    by_cases hz : z ∈ tsupport f
    · rw [indicator_of_mem hz]
      exact hb z
    · rw [indicator_of_not_mem hz]
      exact le_of_eq (by
        by_contra hn
        exact hz (subset_closure (show z ∈ Function.support f from hn)))
  rw [measureReal_compl hm,measureReal_univ_eq_one]
  linarith

end Manin
