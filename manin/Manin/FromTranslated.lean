import Manin.ProductLimit
import Manin.SliceMeasure
import Manin.FromProducts

/-! §4, pp. 27–32. Supply the product-test convergence, slice support
and interval limits. Both routes need the interior fixed-ray limit.
The first takes a uniform box bound directly, as in (S). The second
obtains it from a smoothed estimate, as in (H) and (G). -/

namespace Manin

open MeasureTheory Set Filter

variable {P A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [OpensMeasurableSpace A] [Nonempty P]
    {D : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E}
    {dt : Measure (E →L[ℝ] ℝ)} {ν : Measure (Fin (D.b-1) → ℝ)} [ν.IsAddHaarMeasure]

/-- The common implication, before specifying the source of the box bound. -/
theorem sectionFour_of_translated
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hdt : dt.map e = ν.prod volume)
    (hσ : D.sigma = (ν.restrict (sliceDirections e C)).map (fun v => e.symm (v,1)))
    (ha : a ∈ interior C) (hs : TranslatedConeSupport D C) (hh : LogHeightPairing D a)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : ∀ u ∈ interior (dualRegion C), TranslatedAt D dt u)
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hα : 0 < D.alpha) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    Formula5 D ∧ closure (range D.adelic) = closure X ∧ closure X = S ∧
    D.omega = ω.restrict (closure X) ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) := by
  have hx : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x) :=
    fun x => (he _).trans (hh x)
  have hd : Module.finrank ℝ (Fin (D.b-1) → ℝ) = D.b - 1 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hv := vagueProducts_of_translated e hd hx hdt hσ hs hb ht
  have hk := compactControl_of_translatedCone ha hs hh (sliceSupport_of_map e he hσ)
  have hc := slabCover_of_chart e hx (windowSupport_of_compactControl hk)
  have h5 := formula5_of_intervalTests_and_boxes
    (intervalTests_of_vagueProducts hv hβ.le) hk (hb _) hc
  exact ⟨h5, count_and_closure_of_formula5 hω h5 hα hβ hU hX hS ho⟩

/-- A single compactly supported smoothing measure suffices for the box
estimate. The translated limit still needs its own comparison argument. -/
theorem sectionFour_of_translated_and_smoothing
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hdt : dt.map e = ν.prod volume)
    (hσ : D.sigma = (ν.restrict (sliceDirections e C)).map (fun v => e.symm (v,1)))
    (ha : a ∈ interior C) (hs : TranslatedConeSupport D C) (hh : LogHeightPairing D a)
    (ht : ∀ u ∈ interior (dualRegion C), TranslatedAt D dt u)
    {K : Type*} [Monoid K] [TopologicalSpace K] [MeasurableSpace K]
    {h : K → P → (E →L[ℝ] ℝ)} {orbit : K → P → A} (hr : LocalMetricRatios h orbit)
    (h1 : ∀ x, h 1 x = D.multiheight x)
    {μ : Measure K} [IsProbabilityMeasure μ] {L : Set K}
    (hL : IsCompact L) (hμ : ∀ᵐ k ∂μ, k ∈ L) (hm : SmoothedBound μ h (fun t => t a))
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hα : 0 < D.alpha) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    Formula5 D ∧ closure (range D.adelic) = closure X ∧ closure X = S ∧
    D.omega = ω.restrict (closure X) ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) := by
  obtain ⟨R, hu⟩ := motion_of_ratios (D := D) hr h1 hL hμ
  refine sectionFour_of_translated e he hdt hσ ha hs hh ?_ ht hω hα hβ hU hX hS ho
  intro r
  refine boxMass_of_smoothedBound (r := r) ?_ (variation_of_logHeightPairing hh hu) hm
  intro t v hvt
  rwa [Metric.mem_closedBall, dist_eq_norm] at hvt

end Manin
