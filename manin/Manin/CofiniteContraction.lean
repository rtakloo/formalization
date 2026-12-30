import Manin.LayerBaseChange
import Manin.LocalContraction

/-! Lemma 5.1. Fix a rational direction, then discard finitely many
places. The remaining estimate holds for every admissible vector and
every probability for which the orbit is integrable. -/

namespace Manin
open MeasureTheory LieModule TensorProduct Filter

variable {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Group G]
    {V : Type*} {F N : V → Type*} [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
    [∀ v, Group (N v)] [∀ v, MeasurableSpace (N v)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : ∀ v, N v →* (E ≃ₗᵢ[ℂ] E)) (θ : ∀ v, F v → ℂ)
    {O : ∀ v, AddSubgroup (F v)} {U Z : ∀ v, Set (N v)}
    {ℓ : L →ₗ[K] K} {log : G → L} {lv : ∀ v, N v → F v ⊗[K] L} {n : ℕ}

/-- These pointwise logarithm identities and the conductor test are
independent of the averaging measure and the chosen vector. -/
def LocalLayer (n : ℕ) (lv : ∀ v, N v → F v ⊗[K] L)
    (O : ∀ v, AddSubgroup (F v)) (U Z : ∀ v, Set (N v)) (ξ : L) (v : V) : Prop :=
  (∀ z ∈ Z v, ∀ k, k⁻¹ * z * k ∈ Z v ∧ lv v (k⁻¹ * z * k) - lv v z ∈
    lowerCentralSeries (F v) (F v ⊗[K] L) (F v ⊗[K] L) (n + 2)) ∧
  (∀ x ∉ O v, ∃ t ∈ O v, θ v (t * x) ≠ 1) ∧
  ∃ h : F v → N v, (∀ t ∈ O v, h t ∈ U v) ∧
    ∀ g t, t ∈ O v → g * h t * g⁻¹ * (h t)⁻¹ ∈ Z v ∧
      lv v (g * h t * g⁻¹ * (h t)⁻¹) - t • ⁅lv v g, (1 : F v) ⊗ₜ[K] ξ⁆ ∈
        lowerCentralSeries (F v) (F v ⊗[K] L) (F v ⊗[K] L) (n + 2)

theorem cofinite_higher_contraction
    (hl : ∀ g k, log (g*k) - (log g + log k) ∈ lowerCentralSeries K L L 1)
    (hs : Function.Surjective log)
    (hℓ : ∃ z ∈ lowerCentralSeries K L L (n + 1), ℓ z ≠ 0)
    (hz : ∀ z ∈ lowerCentralSeries K L L (n + 2), ℓ z = 0)
    (hlv : ∀ v g k, lv v (g*k) - (lv v g + lv v k) ∈
      lowerCentralSeries (F v) (F v ⊗[K] L) (F v ⊗[K] L) 1)
    (hsv : ∀ v, Function.Surjective (lv v))
    (hgood : ∀ ξ ∈ lowerCentralSeries K L L n, ∀ᶠ v in cofinite,
      LocalLayer θ n lv O U Z ξ v) :
    ∃ ξ ∈ lowerCentralSeries K L L n,
      (∃ g, ℓ ⁅log g,ξ⁆ ≠ 0) ∧
      (∀ g k, ℓ ⁅log (g*k),ξ⁆ = ℓ ⁅log g,ξ⁆ + ℓ ⁅log k,ξ⁆) ∧
      ∀ᶠ v in cofinite,
        let f := fun g => layerBaseChange (F v) ℓ ⁅lv v g, (1 : F v) ⊗ₜ[K] ξ⁆
        (∃ g, f g ≠ 0) ∧ (∀ g k, f (g*k) = f g + f k) ∧
        ∀ Φ : E, (∀ g ∈ U v, R v g Φ = Φ) →
          (∀ z ∈ Z v, R v z Φ = θ v (layerBaseChange (F v) ℓ (lv v z)) • Φ) →
          ∀ μ : Measure (N v), IsProbabilityMeasure μ →
          Integrable (fun g => R v g Φ) μ →
          ‖∫ g, R v g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 * (⨆ u, μ.real {g | f g - u ∈ O v}) := by
  obtain ⟨ξ,hξ,⟨g,hg⟩,ha⟩ := exists_additive_bracket hl hs hℓ hz
  refine ⟨ξ,hξ,⟨g,hg⟩,ha,?_⟩
  filter_upwards [hgood ξ hξ] with v hv
  obtain ⟨hconj,hcond,h,hU,hcomm⟩ := hv
  obtain ⟨hne,hadd⟩ := layerBaseChange_additive_bracket (F v) hξ hg hz (hlv v) (hsv v)
  refine ⟨hne,hadd,?_⟩
  intro Φ hfix hphase μ hμ hi
  exact higher_local_contraction (R v) (layerBaseChange_zero (F v) hz) hadd hconj hcomm
    hcond (fun t ht => hfix _ (hU t ht)) hphase hi

end Manin
