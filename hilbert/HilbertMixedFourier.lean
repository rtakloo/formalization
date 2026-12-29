import HilbertExceptionalLine

/-! §§23–25. Positive character in the mixed trace. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

theorem mixed_fourier (ψ : K → ℂ) (h : BallConductor (F:=F) w ψ 0)
    (hc : Continuous ψ) (B : ℂ) :
    (∫ u, ψ u * (B * unitAverage w ψ (-u)) ∂μv) =
      (↑((1-q⁻¹)⁻¹) : ℂ) * B := by
  let f := fun x : K => ψ (-x) * ∫ y in unitShell w, ψ (x*y) ∂μv
  have he (u : K) : ψ u * (B * unitAverage w ψ (-u)) =
      (↑((1-q⁻¹)⁻¹) : ℂ) * B * f (-u) := by
    simp only [unitAverage,f,neg_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_neg_eq_self f]
  simp only [f,twisted_shell w h hc,pow_zero,Complex.ofReal_one,mul_one]

end QuadraticTwists.Hilbert.Hecke
