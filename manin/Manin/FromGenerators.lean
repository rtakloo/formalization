import Manin.FromTranslated
import Manin.SlicePositive
import Manin.TransverseHaar

/-! §4, p. 30 and (2). Construct the transverse factor for the chosen
lattice measure, then use the same generators for positivity of the slice
mass and the translate in (1.6). -/

namespace Manin

open MeasureTheory Set Filter

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]

/-- In the given chart, form the slice measure from the unique transverse
Haar factor of dt. Its agreement with the arithmetic data must be checked. -/
noncomputable def quotientSlice (e : (E →L[ℝ] ℝ) ≃L[ℝ] W × ℝ) (C : Set E) :
    Measure (E →L[ℝ] ℝ) :=
  (((exists_transverse_haar dt e).choose).restrict (sliceDirections e C)).map
    (fun v => e.symm (v,1))

theorem quotientSlice_eq (e : (E →L[ℝ] ℝ) ≃L[ℝ] W × ℝ) (C : Set E) {ν : Measure W}
    (hdt : dt.map e = ν.prod volume) :
    quotientSlice dt e C = (ν.restrict (sliceDirections e C)).map (fun v => e.symm (v,1)) := by
  unfold quotientSlice
  rw [transverse_haar_unique (exists_transverse_haar dt e).choose_spec.2 hdt]

variable {P A : Type*} [MeasurableSpace A] [FiniteDimensional ℝ E]
    [TopologicalSpace A] [CompactSpace A] [T2Space A] [OpensMeasurableSpace A] [Nonempty P]
    {D : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E} {G : Finset E}

/-- Joint conclusion with no separate assumption of α positivity, translated
cone support or a transverse Haar factor. Nonzero strict separation,
bigness, generator lower bounds, β positivity and arithmetic data remain. -/
theorem sectionFour_of_generators
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hh : LogHeightPairing D a)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : ∀ u ∈ interior (dualRegion C), TranslatedAt D dt u)
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    Formula5 D ∧ closure (range D.adelic) = closure X ∧ closure X = S ∧
    D.omega = ω.restrict (closure X) ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) := by
  obtain ⟨ν, hν, hdt⟩ := exists_transverse_haar dt e
  rw [quotientSlice_eq dt e C hdt] at hσ
  have hα := alpha_pos_of_generators e he ha hgen hp hσ
  have hs := translatedConeSupport_of_generator_bounds hgen
    (hp.imp fun _ h => h.2) hlow
  exact sectionFour_of_translated e he hdt hσ ha hs hh hb ht hω hα hβ hU hX hS ho

end Manin
