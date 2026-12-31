import Manin.NilResidue
import Manin.SliceContraction

/-! Proposition 9.2. The two estimates on a fixed slice control all
continuous admissible vectors with one rate across layers. -/
namespace Manin
open MeasureTheory ProbabilityTheory

variable {X G C ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π] [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
    (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)) {T : G → C(X,X)}
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)} {v : ι}
    {μ : Measure G} [μ.IsHaarMeasure] {U : Set G}

variable {F : Type} [Field F] {θ : F → ℂ} {f : G → F} {O : AddSubgroup F} {ρ : ℝ}

theorem relative_layer_square
    (hr : ∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hc : IsCompact U) (ho : IsOpen U)
    (hs : NilLayerAt T R χ (L v) θ f O)
    (hcos : ∀ u, (cond μ U).real {g | f g - u ∈ O} ≤ ρ ^ 2)
    (havg : ‖∫ g, θ (f g) ∂cond μ U‖ ≤ ρ)
    (hn : U.Nonempty) (φ : C(X,ℂ)) (he : ∀ z x, φ (R z x) = χ z * φ x) (hl : sliceLevel L v φ) :
    ‖∫ t, B t (ContinuousMap.toLp 2 π ℂ φ) ∂cond μ U‖ ^ 2 ≤
      ‖ContinuousMap.toLp 2 π ℂ φ‖ ^ 2 * ρ ^ 2 := by
  rcases hs with hphase | ⟨k,Z,c,hf,hfix,hphase,hconj,hcomm,hcond⟩
  · rw [norm_sq_of_first_character B (θ := θ) (f := f)
      (fun g => tube_pullback_phase B hr he (hphase g))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) havg 2) (sq_nonneg _)
  · letI := slice_probability_of_compact_open μ hc ho hn
    exact (norm_sq_of_higher_character B (O := O) (θ := θ) (h := k) (Z := Z) (c := c) hf
      (fun t ht => tube_pullback_level B hr hl (hfix t ht))
      (fun g hg => tube_pullback_phase B hr he (hphase g hg)) hconj hcomm hcond
      (integrable_tube_pullback B hr hT μ hc ho hn φ)).trans
      (mul_le_mul_of_nonneg_left (ciSup_le hcos) (sq_nonneg _))

end Manin
