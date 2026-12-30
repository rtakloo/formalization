import Manin.LayerBaseChange
import Manin.LayerFunctional
import Manin.CentralContraction

/-! Lemma 5.1, first layer. One rational linear form gives the
characters used at every place. Both integrals are genuine integrals
when the scalar phase is integrable. -/

namespace Manin
open MeasureTheory LieModule TensorProduct

variable {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Group G]
    {V : Type*} {F N : V → Type*} [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
    [∀ v, Group (N v)] [∀ v, MeasurableSpace (N v)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : ∀ v, N v →* (E ≃ₗᵢ[ℂ] E)) (θ : ∀ v, F v → ℂ)
    {ℓ : L →ₗ[K] K} {log : G → L} {lv : ∀ v, N v → F v ⊗[K] L}

theorem first_layer_contraction
    (hl : ∀ g k, log (g*k) - (log g + log k) ∈ lowerCentralSeries K L L 1)
    (hs : Function.Surjective log) (hℓ : ℓ ≠ 0)
    (hz : ∀ z ∈ lowerCentralSeries K L L 1, ℓ z = 0)
    (hlv : ∀ v g k, lv v (g*k) - (lv v g + lv v k) ∈
      lowerCentralSeries (F v) (F v ⊗[K] L) (F v ⊗[K] L) 1)
    (hsv : ∀ v, Function.Surjective (lv v)) :
    (∃ g, ℓ (log g) ≠ 0) ∧ (∀ g k, ℓ (log (g*k)) = ℓ (log g) + ℓ (log k)) ∧
    ∀ v, let f := fun g => layerBaseChange (F v) ℓ (lv v g)
         (∃ g, f g ≠ 0) ∧ (∀ g k, f (g*k) = f g + f k) ∧
         ∀ Φ : E, (∀ g, R v g Φ = θ v (f g) • Φ) →
           ∀ μ : Measure (N v), IsProbabilityMeasure μ →
           Integrable (fun g => θ v (f g)) μ →
           Integrable (fun g => R v g Φ) μ ∧
           ‖∫ g, R v g Φ ∂μ‖ ^ 2 = ‖Φ‖ ^ 2 * ‖∫ g, θ v (f g) ∂μ‖ ^ 2 := by
  obtain ⟨⟨g,hg⟩,ha⟩ := additive_map_of_first_layer ℓ hℓ hz hl hs
  refine ⟨⟨g,hg⟩,ha,fun v => ?_⟩
  have hne : layerBaseChange (F v) ℓ ≠ 0 := by
    intro he
    exact layerBaseChange_detects (F v) hg (by rw [he]; rfl)
  obtain ⟨hne',ha'⟩ := additive_map_of_first_layer _ hne (layerBaseChange_zero (F v) hz)
    (hlv v) (hsv v)
  refine ⟨hne',ha',fun Φ hphase μ _ hi => ⟨?_,norm_sq_of_first_character (R v) hphase⟩⟩
  rw [funext hphase]
  exact hi.smul_const Φ

end Manin
