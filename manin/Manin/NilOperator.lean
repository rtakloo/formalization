import Manin.TubePullback
import Manin.CentralContraction

/-! §6. Reduce the full-tube estimate for every admissible vector to
the scalar shell estimates and the phase and integral line identities. -/
namespace Manin
open MeasureTheory ProbabilityTheory

variable {X G C ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π] [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
    (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)) {T : G → C(X,X)}
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)} {v : ι}
    {μ : Measure G} [μ.IsHaarMeasure] {U : Set G}

/-- The first layer has a scalar character on the entire group. For
higher layers the character is only needed on Z. -/
def NilShellAction (T : G → C(X,X)) (R : C → X → X) (χ : C → ℂ)
    (l : Set (X → X)) (μ : Measure G) (U : Set G) : Prop :=
  ∃ (F : Type) (_ : Field F) (θ : F → ℂ) (f : G → F),
    ((∀ g, ∃ z, (∀ x, T g x = R z x) ∧ χ z = θ (f g)) ∧
      ‖∫ g, θ (f g) ∂cond μ U‖ ≤ 1 / 2) ∨
    ∃ (O : AddSubgroup F) (h : F → G) (Z : Set G) (c : G → F),
      (∀ g k, f (g*k) = f g + f k) ∧
      (∀ t ∈ O, ⇑(T (h t)) ∈ l) ∧
      (∀ g ∈ Z, ∃ z, (∀ x, T g x = R z x) ∧ χ z = θ (c g)) ∧
      (∀ z ∈ Z, ∀ k, k⁻¹ * z * k ∈ Z ∧ c (k⁻¹ * z * k) = c z) ∧
      (∀ g t, t ∈ O → g * h t * g⁻¹ * (h t)⁻¹ ∈ Z ∧
        c (g * h t * g⁻¹ * (h t)⁻¹) = t * f g) ∧
      (∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1) ∧
      (⨆ u, (cond μ U).real {g | f g - u ∈ O}) ≤ (1 / 2 : ℝ) ^ 2

theorem nil_operator_of_shell
    (hr : ∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hc : IsCompact U) (ho : IsOpen U)
    (hs : NilShellAction T R χ (L v) μ U)
    (hn : U.Nonempty) (φ : C(X,ℂ)) (he : ∀ z x, φ (R z x) = χ z * φ x) (hl : sliceLevel L v φ) :
    ‖∫ t, B t (ContinuousMap.toLp 2 π ℂ φ) ∂cond μ U‖ ^ 2 ≤
      ‖ContinuousMap.toLp 2 π ℂ φ‖ ^ 2 * (1 / 2 : ℝ) ^ 2 := by
  obtain ⟨F,_,θ,f,h⟩ := hs
  rcases h with ⟨hphase,havg⟩ | ⟨O,k,Z,c,hf,hfix,hphase,hconj,hcomm,hcond,hcos⟩
  · rw [norm_sq_of_first_character B (θ := θ) (f := f)
      (fun g => tube_pullback_phase B hr he (hphase g))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) havg 2) (sq_nonneg _)
  · letI := slice_probability_of_compact_open μ hc ho hn
    exact (norm_sq_of_higher_character B (O := O) (θ := θ) (h := k) (Z := Z) (c := c) hf
      (fun t ht => tube_pullback_level B hr hl (hfix t ht))
      (fun g hg => tube_pullback_phase B hr he (hphase g hg)) hconj hcomm hcond
      (integrable_tube_pullback B hr hT μ hc ho hn φ)).trans
      (mul_le_mul_of_nonneg_left hcos (sq_nonneg _))

end Manin
