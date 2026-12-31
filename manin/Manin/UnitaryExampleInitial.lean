import Manin.UnitaryExamplePolynomial
import Manin.UnitaryExampleSplit
import Manin.UnitaryExampleOrder
import Manin.UnitaryExampleDifferential
import Mathlib.Data.Matrix.Notation

/-! Example 9.4. Give the pole and fiber computations for the same
coefficient as in the classification of polynomial homomorphisms.
These are computations on the stated coordinate models. -/
namespace Manin
open Multiplicative MvPolynomial

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [CharZero F] [Algebra.IsQuadraticExtension F K]
    (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (e : K →ₐ[F] L)

theorem unitary_example_initial
    (f : Matrix (Fin 3) (Fin 3) K → F)
    (hm : ∀ x y u v, σ u = -u → σ v = -v →
      f (unitaryExampleExp σ.toRingEquiv x u * unitaryExampleExp σ.toRingEquiv y v) =
        f (unitaryExampleExp σ.toRingEquiv x u) + f (unitaryExampleExp σ.toRingEquiv y v))
    (p : MvPolynomial (Fin 3) F) (hp : p ≠ 0)
    (he : ∀ x (u : LinearMap.ker (Algebra.trace F K)),
      f (unitaryExampleExp σ.toRingEquiv x u.val) =
        MvPolynomial.eval (unitaryExampleChart F K (x,u)) p) :
    ∃ c : K, c ≠ 0 ∧
      (∀ x u, σ u = -u → f (unitaryExampleExp σ.toRingEquiv x u) = Algebra.trace F K (c*x)) ∧
      e c ≠ 0 ∧ e (σ c) ≠ 0 ∧
      (∀ z : L × L × L,
        unitaryExampleTraceBaseChange F L c ((unitaryExampleSplit σ hσ e).symm (z.1,z.2.1)) =
          unitary_example_leading (e c) (e (σ c)) z) ∧
      (Polynomial.idealX (RatFunc L)).valuation (RatFunc (RatFunc L))
        (RatFunc.C (RatFunc.C (e c) + RatFunc.C (e (σ c)) * RatFunc.X) / RatFunc.X) =
          ofAdd (1 : ℤ) ∧
      ∀ q : Quotient (unitaryNormalScale L (L × L × L)),
        let z := (unitaryNormalEquiv L _ q).val
        let v : Fin 3 → L := ![z.1,z.2.1,z.2.2]
        let P := unitaryExamplePolynomial (e c) (e (σ c))
        MvPolynomial.eval v P = unitary_example_leading (e c) (e (σ c)) z ∧
        MvPolynomial.eval v (pderiv 0 P) ≠ 0 := by
  obtain ⟨c,⟨hc,hf⟩,_⟩ := unitary_example_polynomial_trace σ hσ f hm
    (unitaryExampleChart F K) p hp he
  obtain ⟨ha,hb,hl⟩ := unitary_example_split_coefficients σ hσ e hc
  refine ⟨c,hc,hf,ha,hb,fun z => hl z.1 z.2.1,?_,unitary_example_fiber_regular ha _⟩
  simpa only [map_zero,sub_zero] using unitary_example_chart_order ha (e (σ c)) 0

end Manin
