import Manin.BumpMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma

/-! §4, smoothing near the identity. Construct normalized compactly supported
bumps in arbitrary neighborhoods. Finite right level is a separate condition. -/

namespace Manin

open MeasureTheory Set Topology

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]
  (dg : Measure K) [IsFiniteMeasureOnCompacts dg] [Measure.IsOpenPosMeasure dg]

/-- Normalize a nonnegative function whose closed support stays inside U. -/
theorem exists_normalized_bump (a : K) {U : Set K} (hU : U ∈ 𝓝 a) :
    ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ k, 0 ≤ f k) ∧
      tsupport f ⊆ U ∧ (∫ k, f k ∂dg) = 1 := by
  obtain ⟨L, hL, ha, hLU⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨f, hf, hz, hc, hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := a)) isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr ha))
  have ha' : f a = 1 := hf (mem_singleton a)
  have hp : 0 < ∫ k, f k ∂dg :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
      (fun k => (hb k).1) (ha'.trans_ne one_ne_zero)
  refine ⟨fun k => f k / (∫ x, f x ∂dg), f.continuous.div_const _,
    hc.comp_left (g := fun r => r / (∫ x, f x ∂dg)) (zero_div _),
    fun k => div_nonneg (hb k).1 hp.le, ?_, ?_⟩
  · refine (closure_minimal ?_ hL.isClosed).trans (hLU.trans interior_subset)
    apply Function.support_subset_iff'.mpr
    intro k hk
    have hk' : f k = 0 := hz (fun hi => hk (interior_subset hi))
    exact (congrArg (fun r => r / (∫ x, f x ∂dg)) hk').trans (zero_div _)
  · rw [integral_div, div_self hp.ne']

/-- The identity neighborhood carries the entire probability measure. -/
theorem exists_group_bump [One K] {U : Set K} (hU : U ∈ 𝓝 (1 : K)) :
    ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ k, 0 ≤ f k) ∧
      tsupport f ⊆ U ∧ (∫ k, f k ∂dg) = 1 ∧ IsProbabilityMeasure (bumpMeasure dg f) ∧
      ∀ᵐ k ∂bumpMeasure dg f, k ∈ U := by
  obtain ⟨f, hf, hc, hnn, hs, hn⟩ := exists_normalized_bump dg 1 hU
  exact ⟨f, hf, hc, hnn, hs, hn, isProbabilityMeasure_bumpMeasure hf hnn hn,
    (ae_mem_tsupport_bumpMeasure hf).mono fun _ hk => hs hk⟩

end Manin
