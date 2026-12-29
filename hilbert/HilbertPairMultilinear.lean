import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! §24. A family of pure vectors with the product inner product is
already multilinear. Test the defect in one coordinate against pure
vectors and hence against itself. No spanning assumption is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Function
open scoped InnerProductSpace
variable {ι H : Type} [Fintype ι] {X : ι → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : (∀ i, X i) → H)
    (h : ∀ x y, ⟪v x,v y⟫_ℂ = ∏ i, ⟪x i,y i⟫_ℂ)

include h in
theorem paired_update [DecidableEq ι] (x y : ∀ i, X i) (i : ι) (z : X i) :
    ⟪v x,v (update y i z)⟫_ℂ = (∏ j ∈ univ.erase i, ⟪x j,y j⟫_ℂ) * ⟪x i,z⟫_ℂ := by
  rw [h,← prod_erase_mul _ _ (mem_univ i),update_self]
  refine congrArg (· * ⟪x i,z⟫_ℂ) (prod_congr rfl ?_)
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

def pairMultilinear : MultilinearMap ℂ X H where
  toFun := v
  map_update_add' := by
    intro _ y i z t
    have he (x : ∀ i, X i) :
        ⟪v x,v (update y i (z+t)) - (v (update y i z) + v (update y i t))⟫_ℂ = 0 := by
      rw [inner_sub_right,inner_add_right,paired_update v h,paired_update v h,paired_update v h,
        inner_add_right,mul_add,sub_self]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [inner_sub_left,inner_add_left,he,he,he,add_zero,sub_zero]
  map_update_smul' := by
    intro _ y i c z
    have he (x : ∀ i, X i) :
        ⟪v x,v (update y i (c • z)) - c • v (update y i z)⟫_ℂ = 0 := by
      rw [inner_sub_right,inner_smul_right,paired_update v h,paired_update v h,
        inner_smul_right,mul_left_comm,sub_self]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [inner_sub_left,inner_smul_left,he,he,mul_zero,sub_zero]

end QuadraticTwists.Hilbert.Hecke
