import Manin.Comparison
import Manin.SlabGrid

/-! §4, last step. This is the analytic implication with a fixed chart
whose last coordinate evaluates at the anticanonical class. The smoothed
bound and weak convergence of the localized measures are still inputs. -/

namespace Manin

open MeasureTheory Set Filter

variable {P A E K : Type*} [MeasurableSpace A] [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A]
    {D : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E}
    {μ : Measure K} [IsProbabilityMeasure μ] {h : K → P → (E →L[ℝ] ℝ)} {R : ℝ}

/-- Use one fixed ball shape for both the smoothed mass bound and all
the unit strip covers, including the case b = 1. -/
theorem formula5_of_chart
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hl : LocalizedMeasures D) (ha : a ∈ interior C) (hs : TranslatedConeSupport D C)
    (hh : LogHeightPairing D a) (hσ : SliceSupport D C a)
    (hu : ∀ᵐ k ∂μ, ∀ x, ‖h k x - D.multiheight x‖ ≤ R)
    (hm : SmoothedBound μ h (fun t => t a)) : Formula5 D := by
  have hw := windowSupport_of_compactControl (compactControl_of_translatedCone ha hs hh hσ)
  have hc := slabCover_of_chart e (fun x => (he _).trans (hh x)) hw
  refine formula5_of_comparison hl ha hs hh hσ hc (r := ‖e.symm.toContinuousLinearMap‖) ?_ hu hm
  intro t v hv
  rwa [Metric.mem_closedBall, dist_eq_norm] at hv

/-- The test limit, rational closures, positivity and counting asymptotic
under the explicit geometric, analytic and measure hypotheses. -/
theorem jointLimit_of_chart [T2Space A] [OpensMeasurableSpace A] [Nonempty P]
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hl : LocalizedMeasures D) (ha : a ∈ interior C) (hs : TranslatedConeSupport D C)
    (hh : LogHeightPairing D a) (hσ : SliceSupport D C a)
    (hu : ∀ᵐ k ∂μ, ∀ x, ‖h k x - D.multiheight x‖ ≤ R)
    (hm : SmoothedBound μ h (fun t => t a))
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hα : 0 < D.alpha) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    Formula5 D ∧ closure (range D.adelic) = closure X ∧ closure X = S ∧
    D.omega = ω.restrict (closure X) ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) := by
  have h5 := formula5_of_chart e he hl ha hs hh hσ hu hm
  exact ⟨h5, count_and_closure_of_formula5 hω h5 hα hβ hU hX hS ho⟩

end Manin
