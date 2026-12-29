import HilbertTestSpace
import HilbertLocalInversion

/-! §§23–24. Apply the actual Plancherel law to the constructed
test. De la Mora, Explicit Plancherel Measure for PGL₂(F), Thm. 1,
p. 584, is used in its ordinary integrable trace convention.
The zero auxiliary measure from the matrix calculation plays no role. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory LinearMap
variable (D : TestDual) (h : ∀ σ, D.X σ)

/-- A specified real multiplier and its common realizing test. -/
structure SpectralTest where
  f : D.G → ℂ
  smooth : SmoothTest D f
  A : D.Ω → ℝ
  action : ∀ σ v, (∫ g, f g • D.ρ σ g v ∂D.μ) =
    (A σ:ℂ) • (inner (𝕜:=ℂ) (h σ) v • h σ)

variable [MeasurableSpace D.Ω] (pl : Measure D.Ω)

def PlancherelLaw : Prop :=
  ∀ (f : D.G → ℂ) (hf : SmoothTest D f),
    let T := fun σ => testAction D.μ (D.ρ σ) f (smooth_integrable D hf σ)
    (∀ σ, Module.Finite ℂ (range (T σ))) →
      Integrable (fun σ => imageTrace (T σ)) pl ∧ f 1 = ∫ σ, imageTrace (T σ) ∂pl

variable (hu : ∀ σ, ‖h σ‖ = 1) (hp : PlancherelLaw D pl) (B : SpectralTest D h)

omit [MeasurableSpace D.Ω] in
include hu in
theorem spectral_trace (σ : D.Ω) :
    let T := testAction D.μ (D.ρ σ) B.f (smooth_integrable D B.smooth σ)
    Module.Finite ℂ (range T) ∧ imageTrace T = (B.A σ:ℂ) := by
  have e := image_rank_one (testAction D.μ (D.ρ σ) B.f (smooth_integrable D B.smooth σ))
    (h σ) ((B.A σ:ℂ) • h σ) (hu σ) (fun v => (B.action σ v).trans (smul_comm _ _ _))
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hu] at e
  simpa using e

include hp hu in
theorem spectral_integrable :
    Integrable (fun σ => (B.A σ:ℂ)) pl ∧ B.f 1 = ∫ σ, (B.A σ:ℂ) ∂pl := by
  have he := hp B.f B.smooth (fun σ => (spectral_trace D h hu B σ).1)
  simpa only [(fun σ => (spectral_trace D h hu B σ).2)] using he

def spectralModel : LocalPlancherel where
  G := D.G
  μ := D.μ
  Ω := D.Ω
  pl := pl
  X := D.X
  ρ := D.ρ
  rep := D.rep
  f := B.f
  hf := smooth_integrable D B.smooth
  A := fun σ => (B.A σ:ℂ)
  h := h
  unit := hu
  proj := B.action
  at_one := by
    intro g L hf
    have hl : SmoothTest D (leftTest B.f g) :=
      ⟨B.smooth.1.comp_continuous (Homeomorph.mulLeft g).continuous,
       B.smooth.2.comp_homeomorph (Homeomorph.mulLeft g)⟩
    exact (hp _ hl hf).2

include hp hu in
theorem spectral_real :
    Integrable B.A pl ∧ B.f 1 = ((∫ σ, B.A σ ∂pl : ℝ):ℂ) := by
  obtain ⟨hi,he⟩ := spectral_integrable D h pl hu hp B
  exact ⟨by simpa using hi.re,he.trans integral_complex_ofReal⟩

end QuadraticTwists.Hilbert.Hecke
