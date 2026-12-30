import Manin.Localization
import Manin.SectionFourConclusion
import Manin.UpperCount

/-! §4, pp. 29–32. Two independent consequences. The upper count only needs
the box inputs, while the asymptotic also needs product-test convergence. -/

namespace Manin

open MeasureTheory Set Filter

variable {P A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)]
    {D : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E}

variable [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A]
    {K : Type*} [Monoid K] [TopologicalSpace K] [MeasurableSpace K]

/-- Lemma 4.2 upper count after smoothed bounds, without (4.8) or positivity.
The hypothesis on the class is explicit since no slice mass is assumed. -/
theorem count_upper_of_smoothing
    (hdim : Module.finrank ℝ E = D.b) (ha : a ∈ interior C) (hne : a ≠ 0)
    (hs : TranslatedConeSupport D C) (hh : LogHeightPairing D a) (hσ : SliceSupport D C a)
    {h : K → P → (E →L[ℝ] ℝ)} {orbit : K → P → A} (hr : LocalMetricRatios h orbit)
    (h1 : ∀ x, h 1 x = D.multiheight x)
    {μ : Measure K} [IsProbabilityMeasure μ] {L : Set K}
    (hL : IsCompact L) (hμ : ∀ᵐ k ∂μ, k ∈ L) (hm : SmoothedBound μ h (fun t => t a)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ B : ℝ, 2 ≤ B → ((D.window B).card : ℝ) ≤ M * scale D.b B := by
  obtain ⟨e, he⟩ := exists_dualChart hdim hne
  obtain ⟨R, hu⟩ := motion_of_ratios (D := D) hr h1 hL hμ
  have hw := windowSupport_of_compactControl (compactControl_of_translatedCone ha hs hh hσ)
  have hc := slabCover_of_chart e (fun x => (he _).trans (hh x)) hw
  refine count_upper_of_boxes ?_ hc hw
  refine boxMass_of_smoothedBound (r := ‖e.symm.toContinuousLinearMap‖) ?_
    (variation_of_logHeightPairing hh hu) hm
  intro t v hvt
  rwa [Metric.mem_closedBall, dist_eq_norm] at hvt

/-- The second limit, closures, positivity and count from continuous product
tests on the displacement coordinate. No premise uses sharp interval limits. -/
theorem sectionFour_of_vagueProducts [T2Space A] [OpensMeasurableSpace A] [Nonempty P]
    (hdim : Module.finrank ℝ E = D.b) (ha : a ∈ interior C)
    (hs : TranslatedConeSupport D C) (hh : LogHeightPairing D a) (hσ : SliceSupport D C a)
    (hv : VagueProducts D)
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
  exact sectionFour_of_localizedMeasures hdim ha hs hh hσ
    (localizedMeasures_of_vagueProducts hv hβ.le) hr h1 hL hμ hm hω hα hβ hU hX hS ho

end Manin
