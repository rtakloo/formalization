import Manin.BumpFamily
import Manin.UniformLimits

/-! Proposition 4.3 for the supplied metric. The two comparison estimates
apply to one family of small probability measures. The metric change
and the realization of these measures by finite-level bumps are separate. -/

namespace Manin

open Filter Set MeasureTheory

variable {P A E K : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    {D : CountingData P A (E →L[ℝ] ℝ)} {dt : Measure (E →L[ℝ] ℝ)} {C : Set E} {a : E}
    {mean : (A → ℂ) → ((E →L[ℝ] ℝ) → ℝ) → (E →L[ℝ] ℝ) → ℂ}

/-- Uniform comparison on each compact family of interior directions. -/
def CompactBumpError (F : SmoothingFamily D (ContinuousLinearMap.apply ℝ ℝ a) K)
    (C : Set E) (mean : (A → ℂ) → ((E →L[ℝ] ℝ) → ℝ) → (E →L[ℝ] ℝ) → ℂ) : Prop :=
  ∀ J : Set (E →L[ℝ] ℝ), IsCompact J → J ⊆ interior (dualRegion C) →
    BumpError F (atTop ×ˢ (⊤ : Filter J))
      (fun p : ℝ × J => Real.log p.1 • (p.2 : E →L[ℝ] ℝ)) mean

variable [CompactSpace A] [FiniteDimensional ℝ E] [LocallyCompactSpace K]
    [OpensMeasurableSpace K] (F : SmoothingFamily D (ContinuousLinearMap.apply ℝ ℝ a) K)

theorem compactTranslated_of_comparison
    (hh : LogHeightPairing D a) (hm : MeanLimit D dt (deepFilter C) id mean)
    (he : CompactBumpError F C mean) : CompactTranslated D dt C := by
  intro J hJ hs
  have hd := tendsto_deepFilter_of_compact hJ hs
  refine translatedAlong_of_family F hh ?_ (he J hJ hs)
  intro φ g hφ hg hc
  exact (hm φ g hφ hg hc).comp hd

variable [BorelSpace (E →L[ℝ] ℝ)] [dt.IsAddHaarMeasure]

/-- The stronger comparison gives the additional moving-direction limit
and the uniform translated estimates used in the common argument. -/
theorem moving_and_compact_of_comparison
    (hh : LogHeightPairing D a) (hm : MeanLimit D dt (deepFilter C) id mean)
    (he : BumpError F (deepFilter C) id mean) :
    MovingFormula4 D dt C a ∧ CompactTranslated D dt C := by
  have ht := translatedAlong_of_family F hh hm he
  exact ⟨movingFormula4_of_deep hh ht, compactTranslated_of_deep ht⟩

variable [T2Space A] [OpensMeasurableSpace A] [Nonempty P] {G : Finset E}

/-- The common conclusions for the given metric from (4.5) and (4.7),
without assuming either translated convergence or a direct box estimate. -/
theorem commonLimits_of_comparison
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hh : LogHeightPairing D a)
    (hm : MeanLimit D dt (deepFilter C) id mean) (hc : CompactBumpError F C mean)
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    CommonLimits D dt C a X S ω :=
  commonLimits_of_compact e he hσ ha hgen hp hlow hh (boxMass_of_family F hh)
    (compactTranslated_of_comparison F hh hm hc) hω hβ hU hX hS ho

end Manin
