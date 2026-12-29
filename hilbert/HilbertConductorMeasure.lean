import HilbertSpectralInversion
import HilbertLocalTestLemma

/-! §23. Integrability of the trace of an exact cutoff gives finite
Plancherel measure for bounded conductor, including conductor zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable (D : TestDual) (label : D.Ω → LocalLabel) (h : ∀ σ, D.X σ)
  (twist : D.Ω → D.Ω)

theorem extract_spectral_test {r c : ℕ} {J : JointLabel → Prop} {δ : ℝ}
    (ht : localTestConclusion D label h twist r c J δ) :
    ∃ B : SpectralTest D h, ∀ σ, 0 ≤ B.A σ ∧ B.A σ ≤ 1 ∧
      |B.A σ - (if J (twistPair label twist σ) then 1 else 0)| < δ ∧
      (B.A σ ≠ 0 → twistPair label twist σ ∈ jointLabels (max 2 (c+2*r))) := by
  obtain ⟨f,hf,A,hA⟩ := ht
  refine ⟨⟨f,hf,A,fun σ => (hA σ).2.2.2.2⟩,fun σ => ?_⟩
  exact ⟨(hA σ).1,(hA σ).2.1,(hA σ).2.2.1,(hA σ).2.2.2.1⟩

variable [MeasurableSpace D.Ω] (pl : Measure D.Ω) (hp : PlancherelLaw D pl)

include hp in
theorem cutoff_measure (hu : ∀ σ, ‖h σ‖ = 1) (r : ℕ)
    (he : ∃ f : D.G → ℂ, SmoothTest D f ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) =
        if (label σ).1 ≤ max 1 r then inner (𝕜:=ℂ) (h σ) v • h σ else 0) :
    pl {σ | (label σ).1 ≤ r} < ⊤ := by
  exact conductor_cutoff_measure D h pl hu hp (fun σ => (label σ).1) r he

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)
  (H : AmbientModel w D ψ P h)
  (x : D.Ω → ℝ) (L : LocalFamily w D ψ P h H label x)

include hp L in
theorem conductor_measure (hψ : BallConductor (F:=F) w ψ 0) (r : ℕ) :
    pl {σ | (label σ).1 ≤ r} < ⊤ :=
  cutoff_measure D label h pl hp H.unit r
    (family_exact w D ψ P h H label x L hψ _ (le_max_left _ _))

end QuadraticTwists.Hilbert.Hecke
