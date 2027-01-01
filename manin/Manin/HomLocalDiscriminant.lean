import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.FractionalIdeal.Norm

/-! Proposition 13.1, local measures. The absolute norm of the different of a
number field over the rationals is the absolute value of the discriminant. -/
namespace Manin
open Module NumberField
open scoped nonZeroDivisors NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The trace dual of the ring of integers is spanned by the dual of an integral basis. -/
theorem hom_local_trace_dual_span :
    ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars
      ℤ) = Submodule.span ℤ (Set.range ((Algebra.traceForm ℚ K).dualBasis
        (traceForm_nondegenerate ℚ K) (integralBasis K))) := by
  classical
  rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis, FractionalIdeal.coe_dual_one]
  have h : (1 : Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (integralBasis K)) := by
    ext x
    rw [mem_span_integralBasis, Submodule.restrictScalars_mem, Submodule.mem_one]
    exact Iff.rfl
  rw [← h]
  rfl

/-- The fractional norm of the trace dual of the ring of integers is the inverse absolute
discriminant. -/
theorem hom_local_trace_dual_norm :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) *
      |(discr K : ℚ)| = 1 := by
  classical
  set I := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) with hI
  set D := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K)
  have hs := hom_local_trace_dual_span K
  have hli : LinearIndependent ℤ D := D.linearIndependent.restrict_scalars' ℤ
  let e : Submodule.span ℤ (Set.range D) ≃ₗ[ℤ] I := LinearEquiv.ofEq _ _ hs.symm
  let bI : Basis _ ℤ I := (Basis.span hli).map e
  have hb : ((↑) ∘ bI : _ → K) = D := by
    ext i
    change ((Basis.span hli i : Submodule.span ℤ (Set.range D)) : K) = D i
    exact Basis.span_apply hli i
  have h := FractionalIdeal.abs_det_basis_change (RingOfIntegers.basis K) I bI
  rw [hb] at h
  have h1 : (integralBasis K).det D * D.det (integralBasis K) = 1 := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip,
      Matrix.det_one]
  have h2 : D.det (integralBasis K) = (discr K : ℚ) := by
    rw [coe_discr, Algebra.discr_def, Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, LinearMap.BilinForm.dualBasis_repr_apply]
    rfl
  rw [← h, ← h2, ← abs_mul]
  exact (congrArg abs h1).trans abs_one

/-- The absolute norm of the different ideal is the absolute value of the discriminant. -/
theorem hom_local_different_norm :
    Ideal.absNorm (differentIdeal ℤ (𝓞 K)) = (discr K).natAbs := by
  have h := hom_local_trace_dual_norm K
  have h1 := FractionalIdeal.coeIdeal_absNorm (K := K) (differentIdeal ℤ (𝓞 K))
  rw [coeIdeal_differentIdeal ℤ ℚ K, map_inv₀, inv_eq_of_mul_eq_one_right h] at h1
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at h1
  exact_mod_cast h1.symm

/-- The different ideal of a number field is nonzero. -/
theorem hom_local_different_ne_zero : differentIdeal ℤ (𝓞 K) ≠ ⊥ := by
  intro h
  have h1 := hom_local_different_norm K
  rw [h, Ideal.absNorm_bot] at h1
  exact discr_ne_zero K (Int.natAbs_eq_zero.mp h1.symm)

end Manin
