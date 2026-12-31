import Manin.BigScalarLaw

/-! Theorem 10.1, Step 1. Project the one-place marginal to the
local base, without assuming compact support of the pullback. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {ι D : Type*} [MeasurableSpace D] {μ : Measure D} {H : D → ℝ}
    {X Y : ι → Type*}
    [∀ v, TopologicalSpace (X v)] [∀ v, MeasurableSpace (X v)]
    [∀ v, BorelSpace (X v)] [∀ v, SecondCountableTopology (X v)]
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)] [∀ v, BorelSpace (Y v)]
    (P : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (P v)]
    {r : ∀ v, D → X v} (hr : ∀ v, Measurable (r v))
    (e : ∀ v, C(X v,Y v))

include hr in
theorem big_projected_marginal (i : ι)
    (h : ∀ s : Finset ι, Tendsto (fun B : ℝ =>
      bigWeakMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map (fun g (v : s) => r v g)))
      atTop (𝓝 (bigWeakMeasure (Measure.pi (fun v : s => P v)))))
    {f : Y i → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun B : ℝ => (∫ g in {g | H g ≤ B}, f (e i (r i g)) ∂μ) /
      μ.real {g | H g ≤ B}) atTop (𝓝 (∫ z, f z ∂(P i).map (e i))) := by
  classical
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf
  let F := BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC
  let a := Function.update (fun v => (1 : Y v →ᵇ ℝ)) i F
  have he : a i = F := Function.update_self _ _ _
  simpa only [Finset.prod_singleton,he,BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    using big_compact_moments P hr e {i} a (h {i})

end Manin
