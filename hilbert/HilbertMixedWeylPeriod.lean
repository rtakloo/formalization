import HilbertMixedWeylSample
import HilbertMixedFlipPeriod
import HilbertMixedMajorIntegral
import HilbertMixedInversion

/-! §23. Integrate the Weyl coefficient at fixed additive variable. -/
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

theorem mixed_unip_period (σ : L.D.Ω) (u : K) :
    (∫ z, mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (L.h σ) z
      ∂L.P.ν.map (fun z => z⁻¹)) = unitAverage w L.ψ (-u) := by
  have hm := mixed_inv_units w L.P.ν (mixed_excluded_mass w L)
  simp_rw [mixed_unip_sample w L σ u]
  unfold unitIndicator
  rw [integral_mul_const,integral_indicator (shell_meas w),setIntegral_const,
    measureReal_def,hm,ENNReal.toReal_one,one_smul,one_mul]

theorem mixed_weyl_period (σ : L.D.Ω) (u : K) {c : ℕ}
    (T : LevelTable w M R σ c) {ε : ℂ} (B : FrickeData w M R T ε)
    (hi : Integrable (mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (oldVector T.table 0))
      (L.P.ν.map (fun z => z⁻¹))) :
    Integrable (mixedWeylCoeff w L σ u) L.P.ν ∧
    (∫ z, mixedWeylCoeff w L σ u z ∂L.P.ν) = ε * unitAverage w L.ψ (-u) := by
  obtain ⟨ha,hb⟩ := mixed_flip_period w M R T B _ (mixed_inv_dilation w L.P.ν L.H.inv)
    (mixedUnip w L σ u) hi
  have he := funext (mixed_weyl_sample w L σ u B.a B.ne)
  rw [he]
  have hm : Measurable (fun z : K => z⁻¹) := measurable_inv
  refine ⟨ha.comp_measurable hm,?_⟩
  exact (integral_map hm.aemeasurable ha.aestronglyMeasurable).symm.trans
    (hb.trans (congrArg (ε * ·) (mixed_unip_period w L σ u)))

end QuadraticTwists.Hilbert.Hecke
