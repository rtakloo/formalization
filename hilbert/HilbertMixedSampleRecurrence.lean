import HilbertMixedUnipSample
import HilbertMixedFlipPeriod

/-! §23. Dilation of the sampled newvector and the pointwise
recurrence imposed by the shell expansion. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
section Translate
variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t) {σ : M.P.Ω}

theorem mixed_sample_translate (φ : M.P.X σ →ₗ[ℂ] ℂ) (v : M.P.X σ)
    (a : K) (ha : a ≠ 0) :
    mixedSample w M R φ (M.P.ρ σ (torusAt w M R a ha) v) =
      mixedSample w M R φ v ∘ (fun y => a*y) := by
    funext y
    by_cases hy : y ≠ 0
    · have hm : torusAt w M R y hy * torusAt w M R a ha =
          torusAt w M R (a*y) (mul_ne_zero ha hy) := by
        unfold torusAt
        rw [← R.mul]
        apply congrArg R.e
        apply congrArg (projAt w)
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diagAt,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
      rw [Function.comp_apply,mixedSample,mixedSample,dif_pos hy,dif_pos (mul_ne_zero ha hy),
        ← M.P.rep,hm]
    simp [mixedSample,not_ne_iff.mp hy]

end Translate

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H
set_option maxHeartbeats 900000

theorem mixed_sample_recurrence {σ : L.D.Ω} {c : ℕ} (T : LevelTable w M R σ c)
    {ε : ℂ} (B : FrickeData w M R T ε) (u z : K) :
    mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (oldVector T.table 0) z -
      oldFirst T.table * mixedSample w M R (σ:=σ) (mixedUnip w L σ u)
        (oldVector T.table 0) (B.a*z) +
      oldSecond T.table * mixedSample w M R (σ:=σ) (mixedUnip w L σ u)
        (oldVector T.table 0) (B.a^2*z) =
      unitIndicator w z * unitAverage w L.ψ (-u) := by
  let φ := mixedUnip w L σ u
  have hs (j : ℕ) : mixedSample w M R (σ:=σ) φ (oldVector T.table j) z =
      mixedSample w M R (σ:=σ) φ (oldVector T.table 0) (B.a^j*z) := by
    conv_lhs => rw [B.shifts j,mixed_sample_translate]
    rfl
  have he : mixedSample w M R (σ:=σ) φ ((M).P.h σ) z =
      unitIndicator w z * unitAverage w L.ψ (-u) := mixed_unip_sample w L σ u z
  conv_lhs at he => rw [shell_expansion T.table,mixed_sample_linear,hs 1,hs 2,pow_one]
  exact he

end QuadraticTwists.Hilbert.Hecke
