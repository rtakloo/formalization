import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Corollary 6.4, unfolding over a countable group action. -/

namespace Manin

open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction

variable {Γ G X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ G] [MeasurableSpace G] [MeasurableSMul Γ G]
    [MeasurableSpace X] {μ : Measure G} [SMulInvariantMeasure Γ G μ]
    {s : Set G} {π : Measure X} {q : G → X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the quotient, the periodization is integrable and retains the original integral. -/
theorem nil_periodization_integral (hs : IsFundamentalDomain Γ s μ)
    (hq : Measurable q) (hπ : π = (μ.restrict s).map q) {F : G → E} {P : X → E}
    (hF : Integrable F μ) (hP : AEStronglyMeasurable P π)
    (hp : ∀ g, P (q g) = ∑' γ : Γ, F (γ • g)) :
    Integrable P π ∧ (∫ g, F g ∂μ) = ∫ x, P x ∂π := by
  subst π
  let f : Γ → G → E := fun γ g => F (γ • g)
  have hm (γ : Γ) : AEStronglyMeasurable (f γ) (μ.restrict s) :=
    (hF.1.comp_measurePreserving (measurePreserving_smul γ μ)).restrict
  have hfin : (∑' γ, ∫⁻ g in s, ‖f γ g‖ₑ ∂μ) < ∞ :=
    (hs.lintegral_eq_tsum'' (fun g => ‖F g‖ₑ)).symm.trans_lt hF.2
  constructor
  · refine ⟨hP, ?_⟩
    rw [HasFiniteIntegral, lintegral_map' hP.enorm hq.aemeasurable]
    rw [← lintegral_tsum (fun γ => (hm γ).enorm)] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hfin
    change ‖P (q g)‖ₑ ≤ ∑' γ, ‖f γ g‖ₑ
    rw [hp]
    by_cases hf : Summable (fun γ => f γ g)
    · refine le_of_tendsto hf.hasSum.enorm (Eventually.of_forall fun t => ?_)
      refine le_trans ?_ (ENNReal.sum_le_tsum t)
      simp only [enorm_eq_nnnorm, ← ENNReal.coe_finset_sum, ENNReal.coe_le_coe]
      exact nnnorm_sum_le _ _
    · rw [tsum_eq_zero_of_not_summable hf]
      simp
  · rw [integral_map hq.aemeasurable hP, hs.integral_eq_tsum'' F hF]
    simp_rw [hp]
    exact (integral_tsum hm hfin.ne).symm

/-- Unfold a bounded continuous test against a periodization, over ℝ or ℂ. -/
theorem nil_unfold {𝕜 : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜]
    [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology 𝕜]
    (hs : IsFundamentalDomain Γ s μ) (hq : Measurable q)
    (hinv : ∀ (γ : Γ) g, q (γ • g) = q g) (hπ : π = (μ.restrict s).map q)
    {F : G → 𝕜} {P : X → 𝕜} (hF : Integrable F μ) (hP : AEStronglyMeasurable P π)
    (hp : ∀ g, P (q g) = ∑' γ : Γ, F (γ • g)) (Φ : X →ᵇ 𝕜) :
    Integrable (fun x => Φ x * P x) π ∧
      (∫ g, Φ (q g) * F g ∂μ) = ∫ x, Φ x * P x ∂π := by
  have hm : StronglyMeasurable Φ := Φ.continuous.stronglyMeasurable
  refine nil_periodization_integral hs hq hπ
    (hF.bdd_mul (hm.comp_measurable hq).aestronglyMeasurable
      ⟨‖Φ‖, fun g => Φ.norm_coe_le_norm (q g)⟩)
    (hm.aestronglyMeasurable.mul hP) ?_
  intro g
  simp only [Function.comp_apply, hinv, hp, tsum_mul_left]

end Manin
