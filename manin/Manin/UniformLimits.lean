import Manin.FormulaFour
import Manin.TranslationRanges
import Manin.FromGenerators

/-! The two ranges of equation (4) and the common analytic conclusions
once the translated estimates are known. See §4, pp. 27–32. -/

namespace Manin

open Filter Set MeasureTheory

variable {P A E : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    {D : CountingData P A (E →L[ℝ] ℝ)} {dt : Measure (E →L[ℝ] ℝ)} {C : Set E} {a : E}

/-- Uniformity in a compact family is expressed by the product with
the unrestricted filter on its subtype. -/
def UniformFormula4 (D : CountingData P A (E →L[ℝ] ℝ)) (dt : Measure (E →L[ℝ] ℝ))
    (C : Set E) (a : E) : Prop :=
  ∀ J : Set (E →L[ℝ] ℝ), IsCompact J → J ⊆ interior (dualRegion C) →
    Formula4Along D dt (ContinuousLinearMap.apply ℝ ℝ a)
      (atTop ×ˢ (⊤ : Filter J)) Prod.fst (fun p : ℝ × J => p.2.val)

/-- Additional conclusion for (S) and (H). No compactness of the range
of B ↦ u(B) and no regularity of that function are assumed. -/
def MovingFormula4 (D : CountingData P A (E →L[ℝ] ℝ)) (dt : Measure (E →L[ℝ] ℝ))
    (C : Set E) (a : E) : Prop :=
  ∀ u : ℝ → (E →L[ℝ] ℝ),
    (∀ y ∈ C, y ≠ 0 → Tendsto (fun B => Real.log B * u B y) atTop atTop) →
      Formula4Along D dt (ContinuousLinearMap.apply ℝ ℝ a) atTop id u

variable [BorelSpace (E →L[ℝ] ℝ)]

theorem uniformFormula4_of_compact [IsFiniteMeasureOnCompacts dt]
    (hh : LogHeightPairing D a) (ht : CompactTranslated D dt C) : UniformFormula4 D dt C a := by
  intro J hJ hs
  exact formula4Along_of_translated (κ := ContinuousLinearMap.apply ℝ ℝ a)
    hh tendsto_fst (ht J hJ hs)

theorem movingFormula4_of_deep [IsFiniteMeasureOnCompacts dt]
    (hh : LogHeightPairing D a) (ht : TranslatedAlong D dt (deepFilter C) id) :
    MovingFormula4 D dt C a := by
  intro u hu
  have h : Tendsto (fun B => Real.log B • u B) atTop (deepFilter C) :=
    tendsto_deepFilter_iff.mpr fun y hy hn => hu y hy hn
  have ht' := translatedAlong_comp ht h
  exact formula4Along_of_translated (κ := ContinuousLinearMap.apply ℝ ℝ a)
    (B := id) (u := u) hh tendsto_id ht'

/-- In this statement D.omega is already restricted to the Brauer set. The
conclusion identifies it with the restriction to the rational closure. -/
def CommonLimits (D : CountingData P A (E →L[ℝ] ℝ)) (dt : Measure (E →L[ℝ] ℝ))
    (C : Set E) (a : E) (X S : Set A) (ω : Measure A) : Prop :=
  UniformFormula4 D dt C a ∧ Formula5 D ∧ closure (range D.adelic) = closure X ∧
    closure X = S ∧ D.omega = ω.restrict (closure X) ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B)

variable [CompactSpace A] [T2Space A] [OpensMeasurableSpace A] [Nonempty P]
    [FiniteDimensional ℝ E] [dt.IsAddHaarMeasure] {G : Finset E}

theorem commonLimits_of_compact
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hh : LogHeightPairing D a)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : CompactTranslated D dt C)
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    CommonLimits D dt C a X S ω :=
  ⟨uniformFormula4_of_compact hh ht, sectionFour_of_generators dt e he hσ ha hgen hp hlow
    hh hb (translatedAt_of_compact ht) hω hβ hU hX hS ho⟩

end Manin
