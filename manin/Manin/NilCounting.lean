import Manin.NilEscape
import Manin.NilIdentity
import Manin.FromGenerators

/-! Section 6, evaluation at the identity and application of §4.
The chart of boundary coordinates is separate from the transverse
chart of the anticanonical slice. -/
namespace Manin
open MeasureTheory Filter Set

variable {G A E I : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [Fintype I]
    {Γ : Subgroup G} {D : CountingData Γ A (E →L[ℝ] ℝ)}
    {a : E} {u : G → (E →L[ℝ] ℝ)} {ξ : G → A}
    {dt : Measure (E →L[ℝ] ℝ)} {C : Set E} {d : I → E}
    (H : GroupHeight D (ContinuousLinearMap.apply ℝ ℝ a) u ξ)
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] (I → ℝ))
    (he : ∀ t i, e t i = t (d i)) (hd : ∀ i, d i ∈ C ∧ d i ≠ 0)
    (hβ : D.beta = 1)
    (hw : ∀ (φ : A → ℂ) (ψ : (E →L[ℝ] ℝ) → ℂ),
      Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TendstoUniformly (fun t g => ∑' γ : Γ, groupWeight (ContinuousLinearMap.apply ℝ ℝ a)
        u ξ φ ψ t ((γ : G) * g))
        (fun _ => (∫ z, φ z ∂D.omega) * ∫ w, ψ w ∂dt) (@atTop _ (Preorder.lift e)))

include H he hd hβ hw

theorem nil_deep_translated :
    TranslatedAlong D dt (deepFilter C) id ∧ CompactTranslated D dt C := by
  have ht := translatedAlong_of_nil_uniform H hβ hw (nil_deep_escape e he hd)
  exact ⟨ht,compactTranslated_of_deep ht⟩

variable [BorelSpace (E →L[ℝ] ℝ)] [FiniteDimensional ℝ E] [CompactSpace A]
    [T2Space A] [OpensMeasurableSpace A] [dt.IsAddHaarMeasure]

theorem nil_counting_of_uniform [D.omega.IsOpenPosMeasure]
    (b : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (hb : ∀ t, (b t).2 = t a)
    (hσ : D.sigma = quotientSlice dt b C) (ha : a ∈ interior C)
    {S : Finset E}
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ y = ∑ g ∈ S, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ S, 0 < p g)
    (hlow : ∀ g ∈ S, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hbox : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r)) :
    Formula5 D ∧ closure (range D.adelic) = univ ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) := by
  have ht := (nil_deep_translated H e he hd hβ hw).2
  obtain ⟨h5,hcl,hfull,_,hpos,hcount⟩ := sectionFour_of_generators dt b hb hσ ha
    hgen hp hlow H.pairing hbox (translatedAt_of_compact ht)
    (ω := D.omega) (S := univ) (X := univ) (Measure.restrict_univ.symm)
    (by rw [hβ]; exact zero_lt_one) (subset_univ _) (subset_refl _) isClosed_univ isOpen_univ
  exact ⟨h5,hcl.trans hfull,hpos,hcount⟩

end Manin
