import Manin.Translated
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! §4, p. 27 of arXiv:2612.37749v1. The change of test from (4.1)
to (4) is an exact identity for every direction u and B > 1. -/

namespace Manin

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
  [NormedAddCommGroup V]

/-- The inverse-height summand in (4.1) for complex tests. -/
noncomputable def complexWeight (D : CountingData P A V) (φ : A → ℂ)
    (g : V → ℂ) (t : V) (x : P) : ℂ :=
  φ (D.adelic x) * g (D.multiheight x - t) * ((D.height x)⁻¹ : ℝ)

variable [NormedSpace ℝ V]

omit [MeasurableSpace V] in
theorem continuous_exp_test (κ : V →L[ℝ] ℝ) {ψ : V → ℂ} (hψ : Continuous ψ) :
    Continuous (fun w => ψ w * (Real.exp (κ w) : ℂ)) :=
  hψ.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp κ.continuous))

omit [MeasurableSpace V] in
theorem compact_exp_test (κ : V →L[ℝ] ℝ) {ψ : V → ℂ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (fun w => ψ w * (Real.exp (κ w) : ℂ)) :=
  hc.mul_right (f' := fun w => (Real.exp (κ w) : ℂ))

/-- Evaluation at the anticanonical class cancels the inverse height. -/
theorem complexWeight_exp {D : CountingData P A V} (κ : V →L[ℝ] ℝ)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (φ : A → ℂ) (ψ : V → ℂ) {B : ℝ} (hB : 1 < B) (u : V) (x : P) :
    complexWeight D φ (fun w => ψ w * (Real.exp (κ w) : ℂ)) (Real.log B • u) x =
      φ (D.adelic x) * ψ (D.multiheight x - Real.log B • u) / ((B ^ κ u : ℝ) : ℂ) := by
  have hex : Real.exp (κ (D.multiheight x - Real.log B • u)) * (D.height x)⁻¹ =
      (B ^ κ u : ℝ)⁻¹ := by
    rw [map_sub, map_smul, smul_eq_mul, hh, Real.exp_sub, Real.exp_log (D.height_pos x),
      Real.rpow_def_of_pos (zero_lt_one.trans hB), div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ (D.height_pos x).ne', one_mul]
  rw [complexWeight, ← mul_assoc, mul_assoc (_ * _), ← Complex.ofReal_mul, hex,
    Complex.ofReal_inv, div_eq_mul_inv]

/-- The equality of the two series is algebraic. Summability for the
tests of the paper is a separate consequence of finite height windows. -/
theorem tsum_complexWeight_exp {D : CountingData P A V} (κ : V →L[ℝ] ℝ)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (φ : A → ℂ) (ψ : V → ℂ) {B : ℝ} (hB : 1 < B) (u : V) :
    (∑' x, complexWeight D φ (fun w => ψ w * (Real.exp (κ w) : ℂ)) (Real.log B • u) x) =
      (∑' x, φ (D.adelic x) * ψ (D.multiheight x - Real.log B • u)) / ((B ^ κ u : ℝ) : ℂ) := by
  rw [← tsum_div_const]
  exact tsum_congr (complexWeight_exp κ hh φ ψ hB u)

end Manin
