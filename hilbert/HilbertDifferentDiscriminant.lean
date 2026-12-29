import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! §§24–25. Compute the rational norm of the trace dual with the
trace-dual basis, then invert to obtain the norm of the different. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical nonZeroDivisors
variable (F : Type) [Field F] [NumberField F]
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "bF" => NumberField.integralBasis F
local notation "bD" => LinearMap.BilinForm.dualBasis (Algebra.traceForm ℚ F) (traceForm_nondegenerate ℚ F) bF
set_option maxHeartbeats 900000

theorem trace_dual_integer_span :
    ((FractionalIdeal.dual ℤ ℚ (1 : J) : Submodule (𝓞 F) F).restrictScalars ℤ) =
      Submodule.span ℤ (Set.range bD) := by
  rw [FractionalIdeal.coe_dual_one]
  change (Algebra.traceForm ℚ F).dualSubmodule ((1 : Submodule (𝓞 F) F).restrictScalars ℤ) = _
  have h : (1 : Submodule (𝓞 F) F).restrictScalars ℤ =
      Submodule.span ℤ (Set.range bF) := by
    ext x
    exact Submodule.mem_one.trans (NumberField.mem_span_integralBasis F).symm
  rw [h,← LinearMap.BilinForm.dualSubmodule_span_of_basis]

theorem trace_dual_det :
    (bD).det bF = (NumberField.discr F : ℚ) := by
  rw [NumberField.coe_discr,Basis.det_apply,Algebra.discr_def,← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply,Basis.toMatrix_apply,LinearMap.BilinForm.dualBasis_repr_apply]
  rfl

theorem trace_dual_norm :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : J)) =
      |(NumberField.discr F : ℚ)|⁻¹ := by
  let D := FractionalIdeal.dual ℤ ℚ (1 : J)
  let e := LinearEquiv.ofEq _ _ (trace_dual_integer_span F).symm
  let B : Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ D := ((bD).restrictScalars ℤ).map e
  have h := FractionalIdeal.abs_det_basis_change (RingOfIntegers.basis F) D B
  have eq : ((↑) ∘ B : _ → F) = bD := by
    funext i
    exact (bD).restrictScalars_apply ℤ i
  rw [eq] at h
  change |(bF).det bD| = _ at h
  have hi : (bF).det bD = ((bD).det bF)⁻¹ := by
    rw [← Basis.det_inv bD bF,Units.val_inv_eq_inv_val,IsUnit.unit_spec]
  rw [hi,trace_dual_det,abs_inv] at h
  exact h.symm

theorem different_norm_discriminant :
    Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs := by
  apply Nat.cast_injective (R := ℚ)
  rw [← FractionalIdeal.coeIdeal_absNorm (K:=F),coeIdeal_differentIdeal ℤ ℚ F,
    map_inv₀,trace_dual_norm,inv_inv,Int.cast_natAbs,Int.cast_abs]

end QuadraticTwists.Hilbert.Hecke
