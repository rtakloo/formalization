import Manin.TorusDirection
import Manin.NilFullSupport
import Manin.ShiftedLimits

/-! End of Section 9. Restrict the simultaneous limit to the filter
testing all nonzero effective classes. The ambient product measure has
full support before restriction to the Brauer set. -/
namespace Manin
open MeasureTheory Filter Set
open scoped NNReal

variable {P A E L I : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    {D : CountingData P A (E →L[ℝ] ℝ)} {dt : Measure (E →L[ℝ] ℝ)} {C : Set E} {a : E}

theorem relative_deep [Fintype I] [NormedAddCommGroup L] [NormedSpace ℝ L]
    (b : (I → ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) × L) (d : I → E)
    (hc : ∀ t i, b.symm (t,0) i = t (d i)) (hd : ∀ i, d i ∈ C ∧ d i ≠ 0)
    (ht : TranslatedAlong D dt (comap (fun t => b.symm (t,0)) atTop) id) :
    TranslatedAlong D dt (deepFilter C) id :=
  translatedAlong_comp ht (f := id) (tendsto_comap_iff.mpr (torus_deep_escape b d hc hd))

variable [Nonempty P] [FiniteDimensional ℝ E] [BorelSpace (E →L[ℝ] ℝ)]
    [dt.IsAddHaarMeasure] [CompactSpace A] [T2Space A] [OpensMeasurableSpace A]
    {G : Finset E} {X B : Set A} {ω : Measure A} [ω.IsOpenPosMeasure]
    (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hω : D.omega = ω.restrict B) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ B) (hB : IsClopen B)
    (h : (∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r)) ∧
      TranslatedAlong D dt (deepFilter C) id)

include ha hgen hp hlow hω hβ hU hX hB h

theorem relative_end (hh : LogHeightPairing D a)
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D.sigma = quotientSlice dt e C) :
    CommonLimits D dt C a X B ω ∧ MovingFormula4 D dt C a :=
  ⟨commonLimits_of_compact e he hσ ha hgen hp hlow hh h.1 (compactTranslated_of_deep h.2)
    hω hβ hU hX hB.isClosed hB.isOpen, movingFormula4_of_deep hh h.2⟩

theorem relative_end_shift {D' : CountingData P A (E →L[ℝ] ℝ)}
    {m : A → (E →L[ℝ] ℝ)} (hm : MetricShift D D' (ContinuousLinearMap.apply ℝ ℝ a) m)
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D'.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D'.sigma = quotientSlice dt e C) :
    CommonLimits D' dt C a X B (shiftedAmbient ω a m) ∧ MovingFormula4 D' dt C a :=
  ⟨commonLimits_of_metricShift hm h.1 e he hσ ha hgen hp hlow (compactTranslated_of_deep h.2)
    hω hβ hU hX hB.isClosed hB.isOpen, movingFormula4_of_metricShift hm h.1 h.2⟩

end Manin
