import Manin.BigBump
import Manin.BigTail
import Mathlib.Probability.ConditionalProbability

/-! Theorem 10.1, Step 1. A single coordinate of the normalized full
volume is tight when compact tests converge to a Radon probability. -/

namespace Manin

open MeasureTheory ProbabilityTheory Filter Set Topology

variable {G Z : Type*} [MeasurableSpace G] [MeasurableSpace Z]

theorem big_conditional_complement (μ : Measure G) {π : G → Z} (hπ : Measurable π)
    {V : Set G} (hv : μ V ≠ ⊤) {C : Set Z} (hc : MeasurableSet C) :
    μ.real (V ∩ π ⁻¹' Cᶜ) = ((ProbabilityTheory.cond μ V).map π).real Cᶜ * μ.real V := by
  rw [map_measureReal_apply hπ hc.compl]
  by_cases hz : μ V = 0
  · simp only [Measure.real,hz,measure_inter_null_of_null_left _ hz,ENNReal.toReal_zero,mul_zero]
  · simp only [Measure.real,cond_apply' (hπ hc.compl) μ,ENNReal.toReal_mul,ENNReal.toReal_inv]
    have hne : (μ V).toReal ≠ 0 := (ENNReal.toReal_pos hz hv).ne'
    rw [mul_comm ((μ V).toReal)⁻¹,mul_assoc,inv_mul_cancel₀ hne,mul_one]

variable [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure G) {π : G → Z} (hπ : Measurable π) (V : ℝ → Set G)
    (hv : ∀ᶠ B in atTop, μ (V B) ≠ ⊤)
    (P : Measure Z) [IsProbabilityMeasure P] [Measure.InnerRegularCompactLTTop P]

include hπ hv in
theorem big_local_tight
    (h : ∀ f : Z → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      Tendsto (fun B => ∫ z, f z ∂(ProbabilityTheory.cond μ (V B)).map π) atTop (𝓝 (∫ z, f z ∂P))) :
    BigProjectedTight μ π V := by
  intro ε hε
  obtain ⟨f,hf,hc,hb,hfε⟩ := big_local_bump P hε
  have hk : IsCompact (tsupport f) := hc
  refine ⟨tsupport f,hk,?_⟩
  filter_upwards [hv,(h f hf hc (fun z => (hb z).1)).eventually (lt_mem_nhds hfε)]
    with B hB hB'
  by_cases hz : μ (V B) = 0
  · simp [Measure.real,measure_inter_null_of_null_left _ hz,hz]
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ (V B)) := cond_isProbabilityMeasure_of_finite hz hB
  letI : IsProbabilityMeasure ((ProbabilityTheory.cond μ (V B)).map π) :=
    isProbabilityMeasure_map hπ.aemeasurable
  rw [big_conditional_complement μ hπ hB hk.isClosed.measurableSet]
  exact mul_le_mul_of_nonneg_right
    (big_bump_capture _ hf hc (fun z => (hb z).2) hB') measureReal_nonneg

include hπ hv in
theorem big_local_tight_of_integrals
    (h : ∀ f : Z → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      Tendsto (fun B => (∫ g in V B, f (π g) ∂μ) / μ.real (V B)) atTop
        (𝓝 (∫ z, f z ∂P))) :
    BigProjectedTight μ π V := by
  apply big_local_tight μ hπ V hv P
  intro f hf hc hn
  refine (h f hf hc hn).congr' (Eventually.of_forall fun B => ?_)
  change (∫ g in V B, f (π g) ∂μ) / μ.real (V B) =
    ∫ z, f z ∂(ProbabilityTheory.cond μ (V B)).map π
  rw [integral_map hπ.aemeasurable hf.measurable.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  simp only [Measure.real,div_eq_mul_inv,mul_comm]

end Manin
