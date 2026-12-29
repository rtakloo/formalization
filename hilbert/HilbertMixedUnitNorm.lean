import HilbertMixedWeylInversion

/-! §23. Unitarity bounds the Weyl coefficient and the average of
the additive character, uniformly in the unipotent parameter. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
set_option maxHeartbeats 900000


theorem mixed_coeff_norm (σ : L.D.Ω) (g : L.D.G) :
    ‖inner (𝕜:=ℂ) (L.h σ) (L.D.ρ σ g (L.h σ))‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [L.D.norm,L.H.unit,one_mul]

theorem mixed_weyl_norm (σ : L.D.Ω) (u z : K) :
    ‖mixedWeylCoeff w L σ u z‖ ≤ 1 := by
  unfold mixedWeylCoeff
  split
  · exact mixed_coeff_norm w L σ _
  simp

include L in
theorem mixed_unit_norm (σ : L.D.Ω) (u : K) :
    ‖unitAverage w L.ψ (-u)‖ ≤ 1 := by
  have h := mixed_coeff_norm w L σ (mixedDiag w L 1 one_ne_zero * L.P.N u)⁻¹
  rw [mixed_identity_coeff w L σ 1 u one_ne_zero] at h
  simpa [unitIndicator,unitShell] using h

end QuadraticTwists.Hilbert.Hecke
