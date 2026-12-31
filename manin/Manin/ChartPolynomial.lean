import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Section 6. A nonzero boundary equation algebraic over the chart coordinates
cuts out points lying above the zero set of a nonzero coordinate polynomial. -/

namespace Manin

variable {A : Type*} [CommRing A] [IsDomain A] {f : A}

section Relation

variable {R : Type*} [CommRing R] [Algebra R A]

/-- Algebraicity supplies a nonzero annihilator. Removing its powers of X
preserves the relation because the boundary equation is a nonzero divisor. -/
theorem chart_polynomial_relation (ha : IsAlgebraic R f) (hf : f ≠ 0) :
    ∃ p : Polynomial R, Polynomial.aeval f p = 0 ∧ p.coeff 0 ≠ 0 := by
  obtain ⟨p, hp, he⟩ := ha.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hf)
  exact ⟨p, he, hp⟩

theorem chart_polynomial_relation_of_integral [Nontrivial R] (ha : IsIntegral R f)
    (hf : f ≠ 0) :
    ∃ p : Polynomial R, Polynomial.aeval f p = 0 ∧ p.coeff 0 ≠ 0 :=
  chart_polynomial_relation ha.isAlgebraic hf

end Relation

variable {σ K : Type*} [Field K] [Algebra (MvPolynomial σ K) A]

omit [IsDomain A] in
/-- Compatibility of evaluation can be checked on scalars and coordinates. -/
theorem chart_eval_of_coordinates {x : A →+* K} {c : σ → K}
    (hC : ∀ r, x (algebraMap (MvPolynomial σ K) A (MvPolynomial.C r)) = r)
    (hX : ∀ i, x (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)) = c i) :
    x.comp (algebraMap (MvPolynomial σ K) A) = MvPolynomial.eval c := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, hC, MvPolynomial.eval_C]
  · intro i
    rw [RingHom.comp_apply, hX, MvPolynomial.eval_X]

omit [IsDomain A] in
/-- At a zero of f only the constant coefficient survives evaluation. -/
theorem chart_eval_coeff_zero {p : Polynomial (MvPolynomial σ K)}
    (hp : Polynomial.aeval f p = 0) {x : A →+* K} {c : σ → K}
    (hx : x.comp (algebraMap (MvPolynomial σ K) A) = MvPolynomial.eval c) (hz : x f = 0) :
    MvPolynomial.eval c (p.coeff 0) = 0 := by
  have he := congrArg x hp
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hz, Polynomial.eval₂_at_zero,
    hx, map_zero] at he
  exact he

/-- The same coordinate polynomial works at every boundary point of the chart. -/
theorem chart_polynomial_of_algebraic {Y : Type*} {B : Set Y} {p : Y → σ → K}
    (ha : IsAlgebraic (MvPolynomial σ K) f) (hf : f ≠ 0)
    (hpoints : ∀ y ∈ B, ∃ x : A →+* K,
      x.comp (algebraMap (MvPolynomial σ K) A) = MvPolynomial.eval (p y) ∧ x f = 0) :
    ∃ F : MvPolynomial σ K, F ≠ 0 ∧ ∀ y ∈ B, MvPolynomial.eval (p y) F = 0 := by
  obtain ⟨q, hq, hn⟩ := chart_polynomial_relation ha hf
  refine ⟨q.coeff 0, hn, fun y hy => ?_⟩
  obtain ⟨x, hx, hz⟩ := hpoints y hy
  exact chart_eval_coeff_zero hq hx hz

end Manin
