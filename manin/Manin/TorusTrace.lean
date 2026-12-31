import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Action.Submonoid
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Topology.Instances.Real.Lemmas

/-! §7. Restriction of invariant cocharacters to invariant characters.
The integral trace gives the group order times the dual basis. We
divide by that order only on the real coefficient space. -/

namespace Manin

variable (Γ M : Type*) [Group Γ] [AddCommGroup M] [DistribMulAction Γ M]

noncomputable def torusFixed : AddSubgroup M := FixedPoints.addSubgroup Γ M

variable [Fintype Γ]

noncomputable def torusTrace : M →+ ↥(torusFixed Γ M) where
  toFun m := ⟨∑ g : Γ, g • m, by
    change ∀ h : Γ, h • (∑ g : Γ, g • m) = ∑ g : Γ, g • m
    intro h
    rw [Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : Γ => g • m)⟩
  map_zero' := by
    apply Subtype.ext
    change (∑ g : Γ, g • (0 : M)) = 0
    simp
  map_add' x y := by
    apply Subtype.ext
    change (∑ g : Γ, g • (x + y)) = (∑ g : Γ, g • x) + (∑ g : Γ, g • y)
    simp only [smul_add, Finset.sum_add_distrib]

variable {M}

theorem torus_trace_invariant (h : Γ) (m : M) :
    torusTrace Γ M (h • m) = torusTrace Γ M m := by
  apply Subtype.ext
  change (∑ g : Γ, g • h • m) = ∑ g : Γ, g • m
  simp only [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g : Γ => g • m)

theorem torus_trace_fixed (x : ↥(torusFixed Γ M)) :
    torusTrace Γ M x.val = Fintype.card Γ • x := by
  have hx : ∀ g : Γ, g • x.val = x.val := x.property
  apply Subtype.ext
  change (∑ g : Γ, g • x.val) = Fintype.card Γ • x.val
  simp only [hx, Finset.sum_const, Finset.card_univ]

variable {J : Type*} (b : Basis J ℤ ↥(torusFixed Γ M))

noncomputable def torusTracePair (i : J) : M →+ ℤ :=
  (b.coord i).toAddMonoidHom.comp (torusTrace Γ M)

theorem torus_trace_pair_invariant (i : J) (h : Γ) (m : M) :
    torusTracePair Γ b i (h • m) = torusTracePair Γ b i m := by
  change b.coord i (torusTrace Γ M (h • m)) = b.coord i (torusTrace Γ M m)
  rw [torus_trace_invariant]

theorem torus_trace_pair_basis [DecidableEq J] (i j : J) :
    torusTracePair Γ b i (b j).val = if i = j then (Fintype.card Γ : ℤ) else 0 := by
  change b.coord i (torusTrace Γ M (b j).val) = _
  rw [torus_trace_fixed, map_nsmul, Basis.coord_apply, Basis.repr_self_apply, nsmul_eq_mul]
  by_cases h : i = j
  · subst i
    simp
  · simp [h, Ne.symm h]

noncomputable def torusTraceScale (J : Type*) : (J → ℝ) →L[ℝ] (J → ℝ) :=
  (Fintype.card Γ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (J → ℝ)

omit [Group Γ] in
theorem torus_trace_scale_apply (u : J → ℝ) (i : J) :
    torusTraceScale Γ J u i = u i / (Fintype.card Γ : ℝ) := by
  change (Fintype.card Γ : ℝ)⁻¹ * u i = _
  rw [div_eq_mul_inv, mul_comm]

theorem torus_trace_right_inverse [Fintype J] :
    ∃ R : (J → ℝ) →L[ℝ] (J → ℝ), ∀ u j,
      ∑ i, R u i * (torusTracePair Γ b i (b j).val : ℝ) = u j := by
  classical
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨torusTraceScale Γ J, fun u j => ?_⟩
  rw [Fintype.sum_eq_single j]
  · rw [torus_trace_pair_basis, if_pos rfl, Int.cast_natCast, torus_trace_scale_apply,
      div_mul_cancel₀ _ hn]
  · intro i hi
    rw [torus_trace_pair_basis, if_neg hi, Int.cast_zero, mul_zero]

end Manin
