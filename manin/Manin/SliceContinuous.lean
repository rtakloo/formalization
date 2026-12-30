import Manin.SliceRealize

/-! §6.1. Continuous pullbacks of a function by a local action.
Compactness gives continuity into the space with the sup norm. -/

namespace Manin
open MeasureTheory ProbabilityTheory Filter

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (π : Measure X) [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    [Group G] [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [OpensMeasurableSpace G]
    (R : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)) {T : G → C(X,X)}
    {g : G} {S : Set G} {μ : Measure G} {d : G → X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem integrable_slice_pullback (f : C(X,ℂ)) (hT : Continuous (fun p : G × X => T p.1 p.2))
    (g : G) (σ : Measure G) [IsFiniteMeasure σ] :
    Integrable (fun t => f.comp (T (g⁻¹*t))) σ := by
  have hc : Continuous (fun t => f.comp (T (g⁻¹*t))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.continuous.comp (hT.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  refine (integrable_const ‖f‖).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun r => f.norm_coe_le_norm _

theorem slice_eval_of_action (f : C(X,ℂ)) (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t, R t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hd : ∀ t, T (g⁻¹*t) (d g) = d t) [IsFiniteMeasure (cond μ S)] :
    let w := R g⁻¹ (∫ t, R t (ContinuousMap.toLp 2 π ℂ f) ∂cond μ S)
    w ∈ Set.range (ContinuousMap.toLp 2 π ℂ : C(X,ℂ) →L[ℂ] Lp ℂ 2 π) ∧
      sliceRep π w (d g) = (μ.real S)⁻¹ • ∫ t in S, f (d t) ∂μ := by
  have he := translated_slice_eval π R (d := d) (g := g) (S := S) (μ := μ)
    (integrable_slice_pullback f hT g (cond μ S)) (fun t => hr (g⁻¹*t))
    (fun t => by rw [ContinuousMap.comp_apply, hd, sliceRep_toLp])
  simpa only [sliceRep_toLp] using he

end Manin
