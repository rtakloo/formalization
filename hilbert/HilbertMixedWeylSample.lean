import HilbertMixedUnipSample

/-! §25. The inverse Weyl representative gives a torus sample
at the reciprocal argument. The projective scalar is −z⁻¹. -/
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

def mixedWeylCoeff (σ : L.D.Ω) (u z : K) : ℂ :=
  if hz : z ≠ 0 then inner (𝕜:=ℂ) (L.h σ) (L.D.ρ σ (L.H.e (projAt w
    ⟨mixedMatrix z (some 0) u,mixedMatrix_invertible z (some 0) u hz⟩))⁻¹ (L.h σ)) else 0

theorem mixed_weyl_sample (σ : L.D.Ω) (u : K) (a : K) (ha : a ≠ 0) (z : K) :
    mixedWeylCoeff w L σ u z = mixedSample w M R (σ:=σ) (mixedUnip w L σ u)
      (L.D.ρ σ (frickeAt w M R a ha 0) (L.h σ)) z⁻¹ := by
  by_cases hz : z ≠ 0
  · let W := L.H.e (projAt w (frickeRep w a ha 0))
    let g := L.H.e (projAt w ⟨mixedMatrix z (some 0) u,mixedMatrix_invertible z (some 0) u hz⟩)
    have he : mixedDiag w L z hz * W * g = L.P.N u := by
      unfold mixedDiag W g
      rw [← L.H.mul,← L.H.mul,L.H.unip,unipAt]
      apply congrArg L.H.e
      symm
      apply Quotient.sound (s:=scalarRel w)
      refine ⟨Units.mk0 (-z⁻¹) (neg_ne_zero.mpr (inv_ne_zero hz)),?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagAt,frickeRep,mixedMatrix_regular,Matrix.mul_apply,Fin.sum_univ_two,
          div_eq_mul_inv,mul_comm]
    have hi : (L.P.N u)⁻¹ * (mixedDiag w L z hz * W) = g⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [mul_assoc,he,inv_mul_cancel]
    rw [mixedWeylCoeff,dif_pos hz,mixedSample,dif_pos (inv_ne_zero hz)]
    change inner (𝕜:=ℂ) (L.h σ) (L.D.ρ σ g⁻¹ (L.h σ)) =
      inner (𝕜:=ℂ) (L.h σ) (L.D.ρ σ (L.P.N u)⁻¹
        (L.D.ρ σ (mixedDiag w L z hz) (L.D.ρ σ W (L.h σ))))
    rw [← hi,L.D.rep,L.D.rep]
  simp [not_ne_iff.mp hz,mixedWeylCoeff,mixedSample]

end QuadraticTwists.Hilbert.Hecke
