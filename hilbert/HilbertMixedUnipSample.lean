import HilbertMixedTorusLinear
import HilbertMixedIdentity

/-! §23. Identify the zero-extended identity coefficient for every fixed u. -/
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
set_option maxHeartbeats 900000

def mixedUnip (σ : L.D.Ω) (u : K) : L.D.X σ →ₗ[ℂ] ℂ :=
  (innerSL ℂ (L.h σ)).toLinearMap.comp
    (L.D.ρ σ (L.P.N u)⁻¹).toLinearEquiv.toLinearMap

theorem mixed_diag_inverse (z : K) (hz : z ≠ 0) :
    torusAt w M R z hz = (mixedDiag w L z hz)⁻¹ := by
  have h0 : L.P.N 0 = 1 := by
    apply mul_left_cancel (a := L.P.N 0)
    rw [← place_unip_add w L,zero_add,mul_one]
  change L.H.e (projAt w ⟨diagAt w z,by simp [diagAt,Matrix.det_fin_two,hz]⟩) = _
  apply eq_inv_of_mul_eq_one_left
  rw [mixedDiag,← L.H.mul,← h0,L.H.unip,unipAt]
  apply congrArg L.H.e
  apply congrArg (projAt w)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagAt,unip,Matrix.mul_apply,Fin.sum_univ_two,hz]

theorem mixed_unip_sample (σ : L.D.Ω) (u z : K) :
    mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (L.h σ) z =
      unitIndicator w z * unitAverage w L.ψ (-u) := by
  by_cases hz : z ≠ 0
  · rw [mixedSample,dif_pos hz,mixed_diag_inverse w L z hz]
    change inner (𝕜:=ℂ) (L.h σ) (L.D.ρ σ (L.P.N u)⁻¹
      (L.D.ρ σ (mixedDiag w L z hz)⁻¹ (L.h σ))) = _
    rw [← L.D.rep,← mul_inv_rev]
    exact mixed_identity_coeff w L σ z u hz
  simp [mixedSample,not_ne_iff.mp hz,unitIndicator,unitShell]

end QuadraticTwists.Hilbert.Hecke
