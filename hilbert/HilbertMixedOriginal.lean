import HilbertMixedShift
import HilbertMixedJacobian
import HilbertTraceShift

/-! §25. Shift the exceptional identity and Weyl orbital integrals.
The original test is extended by zero to singular matrices. The two
dilations use multiplicative Haar in the inner integral. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

def mixedOriginal (M : M₂) : ℂ :=
  if h : M.det ≠ 0 then originalAt w L (projAt w ⟨M,h⟩) else 0

theorem mixedOriginal_smul (a : K) (ha : a ≠ 0) (M : M₂) :
    mixedOriginal w L (a • M) = mixedOriginal w L M := by
  unfold mixedOriginal
  by_cases h : M.det ≠ 0
  · have hs : (a • M).det ≠ 0 := by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ ha) h
    rw [dif_pos hs,dif_pos h]
    apply congrArg (originalAt w L)
    symm
    exact Quotient.sound ⟨Units.mk0 a ha,rfl⟩
  · have hs : ¬ (a • M).det ≠ 0 := by simp [Matrix.det_smul,not_ne_iff.mp h]
    rw [dif_neg hs,dif_neg h]

theorem mixedOriginal_inner (δ : Option K) (hδ : δ = none ∨ δ = some 0) (u : K) :
    (∫ z, mixedOriginal w L (mixedMatrix z δ (L.Δ*u) * rowScale L.Δ 1) ∂L.P.ν) =
      ∫ z, mixedOriginal w L (mixedMatrix z δ u) ∂L.P.ν := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  rcases hδ with rfl | rfl
  · refine Eq.trans ?_ ((L.H.inv L.Δ⁻¹ (inv_ne_zero hΔ)).integral_comp
      (Homeomorph.mulLeft₀ L.Δ⁻¹ (inv_ne_zero hΔ)).measurableEmbedding
      (fun z => mixedOriginal w L (mixedMatrix z none u)))
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [mixedShift_identity,div_eq_mul_inv,mul_comm z]
  · refine Eq.trans ?_ ((L.H.inv L.Δ hΔ).integral_comp
      (Homeomorph.mulLeft₀ L.Δ hΔ).measurableEmbedding
      (fun z => mixedOriginal w L (mixedMatrix z (some 0) u)))
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [mixedShift_weyl z L.Δ u hΔ,mixedOriginal_smul w L L.Δ hΔ,mul_comm z]

theorem mixedOriginal_shift (δ : Option K) (hδ : δ = none ∨ δ = some 0) :
    (∫ b, τ b * (∫ z, mixedOriginal w L (mixedMatrix z δ b * rowScale L.Δ 1) ∂L.P.ν)
      ∂(differentScale (fun _ => d) w • μ)) =
      (↑(Real.sqrt (q ^ d)) : ℂ) * ∫ u, L.ψ u *
        (∫ z, mixedOriginal w L (mixedMatrix z δ u) ∂L.P.ν) ∂μ := by
  rw [mixedJacobian w (fun _ => d) L.Δ L.hd]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [← L.hψ,mixedOriginal_inner w L δ hδ u]

end QuadraticTwists.Hilbert.Hecke
