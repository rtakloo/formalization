import Manin.UnitaryExampleFiber
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Example 9.4. In split fiber coordinates the first partial
derivative of the leading polynomial is a nonzero constant. -/
namespace Manin
open MvPolynomial

variable {K : Type*} [Field K]

noncomputable def unitaryExamplePolynomial (c d : K) : MvPolynomial (Fin 3) K :=
  C c * X 0 + C d * X 1

theorem unitary_example_fiber_polynomial (c d : K) (z : K × K × K) :
    MvPolynomial.eval ![z.1,z.2.1,z.2.2] (unitaryExamplePolynomial c d) =
      unitary_example_leading c d z := by
  simp only [unitaryExamplePolynomial,map_add,map_mul,eval_C,eval_X]
  rfl

theorem unitary_example_fiber_partial (c d : K) :
    pderiv 0 (unitaryExamplePolynomial c d) = C c := by
  rw [unitaryExamplePolynomial,map_add,pderiv_C_mul,pderiv_C_mul,
    pderiv_X_self,pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),mul_one,mul_zero,add_zero]

theorem unitary_example_fiber_regular {c : K} (hc : c ≠ 0) (d : K)
    (p : Quotient (unitaryNormalScale K (K × K × K))) :
    let z := (unitaryNormalEquiv K _ p).val
    let v : Fin 3 → K := ![z.1,z.2.1,z.2.2]
    MvPolynomial.eval v (unitaryExamplePolynomial c d) = unitary_example_leading c d z ∧
    MvPolynomial.eval v (pderiv 0 (unitaryExamplePolynomial c d)) ≠ 0 := by
  intro z v
  exact ⟨unitary_example_fiber_polynomial c d z,
    by rw [unitary_example_fiber_partial,eval_C]; exact hc⟩

end Manin
