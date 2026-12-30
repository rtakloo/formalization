import Manin.RayLimit
import Manin.TransverseLimit
import Manin.SliceDirections

/-! §4, pp. 30–31. Pass from the interior fixed-ray case of (4.1)
and the absolute box bound to the product tests in (4.8). -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {P A E W : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] [TopologicalSpace A] [CompactSpace A]
    {D : CountingData P A (E →L[ℝ] ℝ)} {C : Set E}
    {dt : Measure (E →L[ℝ] ℝ)} {ν : Measure W} [ν.IsAddHaarMeasure]

omit [CompactSpace A] in
/-- On almost every transverse ray, apply (4.1) in the interior and
(1.6) in the exterior. No limit assumption is needed on the boundary. -/
theorem ae_tendsto_transverseSum (e : (E →L[ℝ] ℝ) ≃L[ℝ] W × ℝ)
    (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x))
    (hdt : dt.map e = ν.prod volume) (hs : TranslatedConeSupport D C)
    (ht : ∀ u ∈ interior (dualRegion C), TranslatedAt D dt u)
    {φ : A → ℂ} {ψ : (E →L[ℝ] ℝ) → ℂ} {q : ℝ → ℝ} {ρ : W → ℝ} {R M : ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hq : Continuous q) (hqc : HasCompactSupport q)
    (hr : Continuous ρ) (hrc : HasCompactSupport ρ) (hn : (∫ w, ρ w ∂ν) = 1)
    (hR : ∀ z, R < z → q z = 0) (hM : 0 ≤ M)
    (hb : ∀ (t : E →L[ℝ] ℝ) (s : Finset P),
      ∑ x ∈ s, ‖translatedWeight D φ (rayTest e q ρ) t x‖ ≤ M) :
    ∀ᵐ v ∂ν, Tendsto (fun B => transverseSum D e φ ψ q ρ R B v) atTop
      (𝓝 ((sliceDirections e C).indicator (fun w =>
        ((∫ z, q z : ℝ) : ℂ) * ((D.beta : ℂ) * (∫ a, φ a ∂D.omega)) * ψ (e.symm (w,1))) v)) := by
  have hnull : ∀ᵐ v ∂ν, v ∉ frontier (sliceDirections e C) := by
    rw [ae_iff]; simpa using frontier_sliceDirections_null e C ν
  filter_upwards [hnull] with v hv
  by_cases h : v ∈ sliceDirections e C
  · rw [indicator_of_mem h]
    have hi : v ∈ interior (sliceDirections e C) := by
      by_contra hn'
      exact hv ⟨subset_closure h, hn'⟩
    exact tendsto_transverseSum e he hdt hφ hψ hq hqc hr hrc hn hR hM hb v
      (ht _ (interior_dualRegion_of_slice e hi))
  rw [indicator_of_not_mem h]
  have hneg : ¬ ∀ y ∈ C, 0 ≤ e.symm (v,1) y := h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_zero_translatedWeight hs hneg φ (compact_rayTest e hqc hrc)]
    with B hB
  simp [transverseSum_eq_sum e he, hB]

/-- The log power comes from integrating the shifted bump. The quotient
measure is specified by its push-forward from the transverse space. -/
theorem vagueProducts_of_translated (e : (E →L[ℝ] ℝ) ≃L[ℝ] W × ℝ)
    (hd : Module.finrank ℝ W = D.b - 1)
    (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x))
    (hdt : dt.map e = ν.prod volume)
    (hσ : D.sigma = (ν.restrict (sliceDirections e C)).map (fun v => e.symm (v,1)))
    (hs : TranslatedConeSupport D C)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : ∀ u ∈ interior (dualRegion C), TranslatedAt D dt u) : VagueProducts D := by
  intro φ ψ hφ hψ hc q hq hqc R hR
  obtain ⟨ρ, hr, hrc, _, hn⟩ := exists_transverse_bump ν
  have hi : Integrable ρ ν := hr.integrable_of_hasCompactSupport hrc
  obtain ⟨M, hM, hm⟩ := translatedWeight_bound hb hφ (continuous_rayTest e hq hr)
    (compact_rayTest e hqc hrc)
  obtain ⟨N, hN⟩ := transverseSum_bound e he hc hψ hm R
  obtain ⟨K, hK, hz⟩ := transverseSum_compact e D φ q R hc hrc
  have hl := ae_tendsto_transverseSum e he hdt hs ht hφ hψ hq hqc hr hrc hn hR hM hm
  have hl' := tendsto_transverse_integral (F := transverseSum D e φ ψ q ρ R)
    e (isClosed_sliceDirections e C).measurableSet hσ hψ hK
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hB => integrable_transverseSum D e φ ψ q hi hB)
    (Eventually.of_forall fun B v _ => hN B v) hz hl
  rw [mul_assoc] at hl'
  refine hl'.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  exact integral_transverseSum D e φ ψ q hi hn hd hB

end Manin
