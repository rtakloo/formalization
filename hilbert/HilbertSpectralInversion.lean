import HilbertSpectralTest

/-! §23. Plancherel inversion at a general group element, including
integrability of the coefficient on the dual. The only inversion
input is the trace formula at 1 for smooth compact tests (De la Mora,
Theorem 1). Applying it to an exact cutoff proves finiteness even for
the spherical stratum, without a measurability assumption on labels. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped Classical

variable (D : TestDual) (h : ∀ σ, D.X σ)
  [MeasurableSpace D.Ω] (pl : Measure D.Ω)
  (hu : ∀ σ, ‖h σ‖ = 1) (hp : PlancherelLaw D pl)

include hu hp

theorem spectral_inversion (B : SpectralTest D h) (g : D.G) :
    Integrable (fun σ => (B.A σ:ℂ) * inner (𝕜:=ℂ) (h σ) (D.ρ σ g⁻¹ (h σ))) pl ∧
    B.f g = ∫ σ, (B.A σ:ℂ) * inner (𝕜:=ℂ) (h σ) (D.ρ σ g⁻¹ (h σ)) ∂pl := by
  have hl : SmoothTest D (leftTest B.f g) :=
    ⟨B.smooth.1.comp_continuous (Homeomorph.mulLeft g).continuous,
     B.smooth.2.comp_homeomorph (Homeomorph.mulLeft g)⟩
  have ht (σ) := translated_test_trace D.μ (D.ρ σ) B.f (D.rep σ)
    (smooth_integrable D B.smooth σ) g (h σ) (hu σ) (B.A σ) (B.action σ)
  obtain ⟨hi,he⟩ := hp _ hl (fun σ => (ht σ).1)
  rw [leftTest,mul_one] at he
  exact ⟨hi.congr (Filter.Eventually.of_forall fun σ => (ht σ).2),
    he.trans (integral_congr_ae (Filter.Eventually.of_forall fun σ => (ht σ).2))⟩

theorem exact_cutoff_measure (S : Set D.Ω)
    (he : ∃ f : D.G → ℂ, SmoothTest D f ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) =
        if σ ∈ S then inner (𝕜:=ℂ) (h σ) v • h σ else 0) :
    pl S < ⊤ := by
  obtain ⟨f,hf,hT⟩ := he
  let A := fun σ => if σ ∈ S then (1:ℝ) else 0
  let B : SpectralTest D h := ⟨f,hf,A,by
    intro σ v
    rw [hT]
    unfold A
    split <;> simp⟩
  have hi := (spectral_real D h pl hu hp B).1
  refine measure_lt_top_mono ?_ (hi.measure_ge_lt_top zero_lt_one)
  intro σ hs
  change 1 ≤ A σ
  rw [show A σ = 1 from if_pos hs]

theorem conductor_cutoff_measure (c : D.Ω → ℕ) (r : ℕ)
    (he : ∃ f : D.G → ℂ, SmoothTest D f ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) =
        if c σ ≤ max 1 r then inner (𝕜:=ℂ) (h σ) v • h σ else 0) :
    pl {σ | c σ ≤ r} < ⊤ := by
  have hsub : {σ | c σ ≤ r} ⊆ {σ | c σ ≤ max 1 r} := by
    intro σ hs
    exact (show c σ ≤ r from hs).trans (le_max_right 1 r)
  refine measure_lt_top_mono hsub
    (exact_cutoff_measure D h pl hu hp {σ | c σ ≤ max 1 r} ?_)
  obtain ⟨f,hf,hT⟩ := he
  refine ⟨f,hf,fun σ v => ?_⟩
  by_cases hσ : c σ ≤ max 1 r <;> simp only [hT,Set.mem_setOf_eq,hσ,if_true,if_false]

end QuadraticTwists.Hilbert.Hecke
