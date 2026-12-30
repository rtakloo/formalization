import Manin.Specialization
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §4, (4.8). The target is the product of the adelic, slice and
Lebesgue measures multiplied by the single Brauer factor. -/

namespace Manin

open MeasureTheory

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- Target of the vague convergence in (4.8) in the order (a,v,z). -/
noncomputable def limitSlice (D : CountingData P A V) : Measure (A × V × ℝ) :=
  ENNReal.ofReal D.beta • D.omega.prod (D.sigma.prod volume)

theorem isFiniteMeasureOnCompacts_limitSlice [TopologicalSpace A] [TopologicalSpace V]
    (D : CountingData P A V) : IsFiniteMeasureOnCompacts (limitSlice D) := by
  letI := D.omega_finite
  letI := D.sigma_finite
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

/-- The product integral is exactly the coefficient in VagueProducts. -/
theorem integral_limitSlice {D : CountingData P A V} (hβ : 0 ≤ D.beta)
    (φ : A → ℂ) (ψ : V → ℂ) (q : ℝ → ℝ) :
    (∫ p : A × V × ℝ, φ p.1 * ψ p.2.1 * (q p.2.2 : ℂ) ∂limitSlice D) =
      ((∫ z, q z : ℝ) : ℂ) * ((D.beta : ℂ) * (∫ x, φ x ∂D.omega) * (∫ v, ψ v ∂D.sigma)) := by
  letI := D.omega_finite
  letI := D.sigma_finite
  rw [limitSlice, integral_smul_measure, ENNReal.toReal_ofReal hβ, Complex.real_smul]
  simp only [mul_assoc]
  rw [integral_prod_mul φ (fun p : V × ℝ => ψ p.1 * (q p.2 : ℂ)),
    integral_prod_mul ψ (fun z => (q z : ℂ)), integral_complex_ofReal]
  ac_rfl

end Manin
