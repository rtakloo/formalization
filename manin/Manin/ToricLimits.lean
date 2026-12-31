import Manin.TorusPartial
import Manin.ToricTranslated
import Manin.ToricUpper
import Manin.UniformLimits

/-! Corollary 8.5. From the partial sum on the trivial unipotent group
with mass one to both versions of the translated formula, the height
asymptotic, the boundary distribution and the rational closure. -/

namespace Manin

open MeasureTheory Filter Set

variable {K A E : Type*} [Group K] {Γ : Subgroup K}
    [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    {D : CountingData Γ A (E →L[ℝ] ℝ)} {dt : Measure (E →L[ℝ] ℝ)}
    [dt.IsAddHaarMeasure] {C : Set E} {a : E} {G : Finset E}

theorem toric_limits
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (he : ∀ t, (e t).2 = t a)
    (hσ : D.sigma = quotientSlice dt e C) (ha : a ∈ interior C)
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ y = ∑ g ∈ G, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ G, 0 < p g)
    (hlow : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hh : LogHeightPairing D a)
    (h : ∀ (φ : A → ℂ) (ψ : (E →L[ℝ] ℝ) → ℂ), Continuous φ → Continuous ψ →
      HasCompactSupport ψ → TorusPartial Γ (Measure.dirac ())
        (fun t z => (((D.height z.1)⁻¹ : ℝ) : ℂ) * (φ (D.adelic z.1) * ψ (D.multiheight z.1 - t)))
        (deepFilter C) ((D.beta : ℂ) * (∫ x, φ x ∂D.omega) * ∫ v, ψ v ∂dt))
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    CommonLimits D dt C a X S ω ∧ MovingFormula4 D dt C a := by
  have ht : TranslatedAlong D dt (deepFilter C) id :=
    translatedAlong_of_toric fun φ ψ hφ hψ hk => (h φ ψ hφ hψ hk).2
  have hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r) := by
    apply boxMass_of_toric_upper
    intro φ ψ hφ hψ hk
    obtain ⟨M,hM⟩ := (h φ ψ hφ hψ hk).1
    exact ⟨M,fun t => ⟨(hM t).2.1,(hM t).2.2.1⟩⟩
  exact ⟨commonLimits_of_compact e he hσ ha hgen hp hlow hh hb
    (compactTranslated_of_deep ht) hω hβ hU hX hS ho,movingFormula4_of_deep hh ht⟩

end Manin
