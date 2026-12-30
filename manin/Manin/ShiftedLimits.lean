import Manin.FromComparison
import Manin.MetricTransfer
import Manin.MetricSupport

/-! §4, p. 30. Transfer the two ranges of (4) and the common conclusions
from estimates for one metric. Neither box nor comparison estimates are
required a second time for the changed metric. -/

namespace Manin

open Filter MeasureTheory Set

variable {P A E K : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [OpensMeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] {dt : Measure (E →L[ℝ] ℝ)} [dt.IsAddHaarMeasure]
    {D D' : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E}
    {m : A → (E →L[ℝ] ℝ)} (h : MetricShift D D' (ContinuousLinearMap.apply ℝ ℝ a) m)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))

include h hb in
theorem compactTranslated_of_metricShift (ht : CompactTranslated D dt C) :
    CompactTranslated D' dt C :=
  fun J hJ hs => translatedAlong_of_metricShift h hb (ht J hJ hs)

include h hb in
theorem movingFormula4_of_metricShift (ht : TranslatedAlong D dt (deepFilter C) id) :
    MovingFormula4 D' dt C a :=
  movingFormula4_of_deep h.pairing' (translatedAlong_of_metricShift h hb ht)

/-- The new ambient adelic measure. The displacement is evaluated at the
anticanonical class and the sign comes from the inverse height. -/
noncomputable def shiftedAmbient (ω : Measure A) (a : E) (m : A → (E →L[ℝ] ℝ)) : Measure A :=
  ω.withDensity fun x => ENNReal.ofReal (Real.exp (-(m x a)))

variable [FiniteDimensional ℝ E] [Nonempty P] {G : Finset E}
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]

include h hb in
/-- The direct route takes the estimates for the original data only.
Use the quotient and dimension for the target of the count. -/
theorem commonLimits_of_metricShift
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D'.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D'.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (ht : CompactTranslated D dt C) (hω : D.omega = ω.restrict S) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    CommonLimits D' dt C a X S (shiftedAmbient ω a m) := by
  have hf : Continuous (fun x => Real.exp (-(m x a))) :=
    Real.continuous_exp.comp (((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp h.continuous).neg)
  letI : (shiftedAmbient ω a m).IsOpenPosMeasure :=
    openPos_of_metricDensity ω hf (fun _ => Real.exp_pos _)
  have hω' : D'.omega = (shiftedAmbient ω a m).restrict S := by
    rw [h.omega, hω, shiftedAmbient, restrict_metricDensity ω _ hS.measurableSet]
    rfl
  have hb' := boxMass_of_metricChange _ h.pairing h.pairing' h.shift h.continuous hb
  exact commonLimits_of_compact e he hσ ha hgen hp
    (generator_bounds_of_metricChange h.shift h.continuous hlow) h.pairing' hb'
    (compactTranslated_of_metricShift h hb ht) hω' (h.beta.symm ▸ hβ)
    (by rw [h.adelic]; exact hU) hX hS ho

variable [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    [LocallyCompactSpace K] [OpensMeasurableSpace K]
    (F : SmoothingFamily D (ContinuousLinearMap.apply ℝ ℝ a) K)
    {mean : (A → ℂ) → ((E →L[ℝ] ℝ) → ℝ) → (E →L[ℝ] ℝ) → ℂ}

include h in
/-- Comparison estimates for the original metric suffice for (4) on
compact direction families and for (5) with the changed metric. -/
theorem commonLimits_of_shiftedComparison
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D'.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D'.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hm : MeanLimit D dt (deepFilter C) id mean) (hc : CompactBumpError F C mean)
    (hω : D.omega = ω.restrict S) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    CommonLimits D' dt C a X S (shiftedAmbient ω a m) :=
  commonLimits_of_metricShift h (boxMass_of_family F h.pairing) e he hσ ha hgen hp hlow
    (compactTranslated_of_comparison F h.pairing hm hc) hω hβ hU hX hS ho

omit [Nonempty P] in
include h F in
/-- The stronger comparison used in (H) transfers the moving limit too. -/
theorem movingFormula4_of_shiftedComparison
    (hm : MeanLimit D dt (deepFilter C) id mean) (hc : BumpError F (deepFilter C) id mean) :
    MovingFormula4 D' dt C a :=
  movingFormula4_of_metricShift h (boxMass_of_family F h.pairing)
    (translatedAlong_of_family F h.pairing hm hc)

end Manin
