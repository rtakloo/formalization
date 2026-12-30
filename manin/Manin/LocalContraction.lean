import Manin.CentralContraction
import Manin.LieContraction

/-! Lemma 5.1 for a single completion. The two group congruences are
in logarithmic coordinates modulo the next Lie ideal. -/

namespace Manin
open LieModule MeasureTheory

variable {K L G E : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Group G] [MeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} {log : G → L} {ℓ : L →ₗ[K] K} {Z : Set G}
    {O : AddSubgroup K} {θ : K → ℂ} {h : K → G} {ξ : L} {Φ : E}

theorem higher_local_contraction (R : G →* (E ≃ₗᵢ[ℂ] E))
    (hz : ∀ x ∈ lowerCentralSeries K L L (n + 2), ℓ x = 0)
    (hf : ∀ a b, ℓ ⁅log (a*b),ξ⁆ = ℓ ⁅log a,ξ⁆ + ℓ ⁅log b,ξ⁆)
    (hconj : ∀ z ∈ Z, ∀ k, k⁻¹ * z * k ∈ Z ∧
      log (k⁻¹ * z * k) - log z ∈ lowerCentralSeries K L L (n + 2))
    (hcomm : ∀ g t, t ∈ O → g * h t * g⁻¹ * (h t)⁻¹ ∈ Z ∧
      log (g * h t * g⁻¹ * (h t)⁻¹) - t • ⁅log g,ξ⁆ ∈ lowerCentralSeries K L L (n + 2))
    (hcond : ∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1)
    (hfix : ∀ t ∈ O, R (h t) Φ = Φ)
    (hphase : ∀ z ∈ Z, R z Φ = θ (ℓ (log z)) • Φ)
    {μ : Measure G} [IsProbabilityMeasure μ] (hi : Integrable (fun g => R g Φ) μ) :
    ‖∫ g, R g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 *
      (⨆ u, μ.real {g | ℓ ⁅log g,ξ⁆ - u ∈ O}) := by
  refine norm_sq_of_higher_character (f := fun g => ℓ ⁅log g,ξ⁆)
    (c := fun z => ℓ (log z)) R hf hfix hphase ?_ ?_ hcond hi
  · intro z hZ k
    obtain ⟨hmem,hk⟩ := hconj z hZ k
    exact ⟨hmem,by simpa only [map_sub,sub_eq_zero] using hz _ hk⟩
  · intro g t ht
    obtain ⟨hmem,he⟩ := hcomm g t ht
    exact ⟨hmem,by simpa only [map_sub,sub_eq_zero,map_smul,smul_eq_mul] using hz _ he⟩

end Manin
