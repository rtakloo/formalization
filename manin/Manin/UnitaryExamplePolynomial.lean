import Mathlib.Algebra.CharZero.Infinite
import Manin.UnitaryExampleAbelian
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Example 9.4. Exponential coordinates are a three-dimensional
base-field vector space. A polynomial on this space restricts to
a polynomial on every scalar line. -/
namespace Manin
open Module

variable {F K : Type*} [Field F] [Field K]

theorem unitary_example_polynomial_line {ι : Type*} (p : MvPolynomial ι F) (x : ι → F) :
    ∃ q : Polynomial F, ∀ t : F, MvPolynomial.eval (t • x) p = q.eval t := by
  let v := fun i => Polynomial.X * Polynomial.C (x i)
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C v p,fun t => ?_⟩
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
    apply RingHom.ext
    intro a
    exact Polynomial.eval_C
  have hv : (fun i => Polynomial.evalRingHom t (v i)) = t • x := by
    funext i
    change (Polynomial.X * Polynomial.C (x i)).eval t = t * x i
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  change MvPolynomial.eval₂Hom (RingHom.id F) (t • x) p =
    Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C v p)
  rw [MvPolynomial.map_eval₂Hom,hC,hv]

theorem unitary_example_polynomial_nonzero {ι : Type*} [Infinite F] {p : MvPolynomial ι F}
    (hp : p ≠ 0) : ∃ x, MvPolynomial.eval x p ≠ 0 := by
  by_contra! h
  apply hp
  exact MvPolynomial.funext fun x => by rw [h x,map_zero]

variable [Algebra F K] [CharZero F] [Algebra.IsQuadraticExtension F K]

theorem unitary_example_finrank (F K : Type*) [Field F] [Field K] [Algebra F K]
    [CharZero F] [Algebra.IsQuadraticExtension F K] :
    finrank F (K × ↥(LinearMap.ker (Algebra.trace F K))) = 3 := by
  have h := (Algebra.trace F K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective F K),finrank_top,
    Module.finrank_self,Algebra.IsQuadraticExtension.finrank_eq_two] at h
  rw [Module.finrank_prod,Algebra.IsQuadraticExtension.finrank_eq_two]
  omega

noncomputable def unitaryExampleChart (F K : Type*) [Field F] [Field K] [Algebra F K]
    [CharZero F] [Algebra.IsQuadraticExtension F K] :
    (K × ↥(LinearMap.ker (Algebra.trace F K))) ≃ₗ[F] (Fin 3 → F) :=
  (Module.finBasisOfFinrankEq F _ (unitary_example_finrank F K)).equivFun

theorem unitary_example_polynomial_trace (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1)
    (f : Matrix (Fin 3) (Fin 3) K → F)
    (hm : ∀ x y u v, σ u = -u → σ v = -v →
      f (unitaryExampleExp σ.toRingEquiv x u * unitaryExampleExp σ.toRingEquiv y v) =
        f (unitaryExampleExp σ.toRingEquiv x u) + f (unitaryExampleExp σ.toRingEquiv y v))
    (e : (K × ↥(LinearMap.ker (Algebra.trace F K))) ≃ₗ[F] (Fin 3 → F))
    (p : MvPolynomial (Fin 3) F) (hp : p ≠ 0)
    (he : ∀ x (u : LinearMap.ker (Algebra.trace F K)),
      f (unitaryExampleExp σ.toRingEquiv x u.val) = MvPolynomial.eval (e (x,u)) p) :
    ∃! c : K, c ≠ 0 ∧ ∀ x u, σ u = -u →
      f (unitaryExampleExp σ.toRingEquiv x u) = Algebra.trace F K (c*x) := by
  apply unitary_example_hom_trace σ hσ f hm
  · intro x
    obtain ⟨q,hq⟩ := unitary_example_polynomial_line p (e (x,0))
    refine ⟨q,fun t => ?_⟩
    have h := he (t • x) 0
    have hs : e (t • x,0) = t • e (x,0) := by
      rw [← map_smul]
      simp
    rw [hs,hq] at h
    exact h
  · obtain ⟨a,ha⟩ := unitary_example_polynomial_nonzero hp
    obtain ⟨⟨x,u⟩,rfl⟩ := e.surjective a
    exact ⟨x,u.val,(unitary_example_trace_zero σ hσ _).mp u.property,
      (he x u).trans_ne ha⟩

end Manin
