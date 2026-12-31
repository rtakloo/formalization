import Manin.ToricIdentity
import Manin.ToricTranslated
import Manin.ToricUpper

/-! Corollary 8.5. Apply the conclusion of Proposition 8.4 to the
trivial unipotent group with unit Dirac mass. The same family of
partial sums yields the translated limit and the discrete box bound,
before any choice of cone or direction filter. -/

namespace Manin
open MeasureTheory Filter

variable {K A V W L : Type*} [Group K] {Γ : Subgroup K}
    [TopologicalSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [ProperSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : CountingData Γ A V} {u : K × Unit → W} {ξ : K × Unit → A}
    {S : Set A} {ω : Measure A} {β : ℕ} {dt : Measure V} {l : Filter V}

theorem relative_torus (e : W ≃L[ℝ] V × L) (κ : W →L[ℝ] ℝ)
    (hu : ∀ γ : Γ, (e (u ((γ : K), ()))).1 = D.multiheight γ)
    (hξ : ∀ γ : Γ, ξ ((γ : K), ()) = D.adelic γ)
    (hw : ∀ γ : Γ, Real.exp (-κ (u ((γ : K), ()))) = (D.height γ)⁻¹)
    (hω : D.omega = ω.restrict S) (hβ : D.beta = (β : ℝ))
    (ht : ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TorusPartial Γ (Measure.dirac ())
        (torusOriginal (fun z => Real.exp (-κ (u (torusBase z))))
          (fun z => (e (u (torusBase z))).1) (ξ ∘ torusBase) φ ψ)
        l ((β : ℂ) * (∫ z in S, φ z ∂ω) * ∫ v, ψ v ∂dt)) :
    TranslatedAlong D dt l id ∧
      ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r) := by
  let pr := (ContinuousLinearMap.fst ℝ V L).comp e.toContinuousLinearMap
  have h (φ : A → ℂ) (ψ : V → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
      (hk : HasCompactSupport ψ) :=
    toric_identity (D := D) (u := u) (ξ := ξ) (φ := φ) (ψ := ψ)
      pr κ hu hξ hw hω hβ (ht φ ψ hφ hψ hk)
  constructor
  · exact translatedAlong_of_toric fun φ ψ hφ hψ hk => (h φ ψ hφ hψ hk).2
  · apply boxMass_of_toric_upper
    intro φ ψ hφ hψ hk
    obtain ⟨M, hM⟩ := (h φ ψ hφ hψ hk).1
    exact ⟨M, fun t => ⟨(hM t).2.1, (hM t).2.2.1⟩⟩

end Manin
