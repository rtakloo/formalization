import HilbertWhittakerShell
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! §24. Mellin transform of the raw exceptional shell in the original
Whittaker character. Its support has norm q^d, so no restriction on
the complex exponent and no change of Haar normalization is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (σ : L.D.Ω)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
attribute [local instance] localMeas localBorel localProper hHaar

theorem mellinShell_weight (s : ℂ) (y : fieldAt w) :
    whittakerAt w L σ (L.h σ) y * (‖y‖ : ℂ) ^ s =
      whittakerAt w L σ (L.h σ) y * ((q ^ d : ℝ) : ℂ) ^ s := by
  by_cases hy : L.Δ⁻¹ * y ∈ unitShell w
  · have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
    have he : ‖y‖ = q ^ d := calc
      ‖y‖ = ‖L.Δ * (L.Δ⁻¹ * y)‖ := by rw [mul_inv_cancel_left₀ hΔ]
      _ = q ^ d := by rw [norm_mul,L.hd,show ‖L.Δ⁻¹ * y‖ = 1 from hy,mul_one]
    rw [he]
  rw [whittakerAt,L.H.vector,unitIndicator,Set.indicator_of_not_mem hy,zero_mul,zero_mul]

theorem mellinShell (s : ℂ) :
    Integrable (fun y => whittakerAt w L σ (L.h σ) y * (‖y‖ : ℂ) ^ s) L.P.ν ∧
      (∫ y, whittakerAt w L σ (L.h σ) y * (‖y‖ : ℂ) ^ s ∂L.P.ν) =
        ((q ^ d : ℝ) : ℂ) ^ s := by
  obtain ⟨hi,hm⟩ := whittaker_shell_mellin w L σ
  simp_rw [mellinShell_weight w L σ s]
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const,hm,one_mul]

theorem mellinShell_zero :
    (∫ y, whittakerAt w L σ (L.h σ) y * (‖y‖ : ℂ) ^ (0 : ℂ) ∂L.P.ν) = 1 := by
  rw [(mellinShell w L σ 0).2,Complex.cpow_zero]

end QuadraticTwists.Hilbert.Hecke
