import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Basic

/-! §7, equation (torjac). For a full-rank lattice inclusion, the
restriction map on integral duals has the same index. Its real
coordinate matrix is the transpose, with that absolute determinant. -/

namespace Manin

variable {J L M : Type*} [Fintype J] [AddCommGroup L] [AddCommGroup M]
    (a : Basis J ℤ L) (b : Basis J ℤ M) (f : L →ₗ[ℤ] M) (hf : Function.Injective f)

include a b hf in
theorem torus_index_finite : Finite (M ⧸ LinearMap.range f) := by
  letI := Module.Free.of_basis b
  letI := Module.Finite.of_basis b
  apply Submodule.finiteQuotientOfFreeOfRankEq
  rw [LinearMap.finrank_range_of_inj hf, Module.finrank_eq_card_basis a,
    Module.finrank_eq_card_basis b]

include a b hf in
theorem torus_index_pos : 0 < Nat.card (M ⧸ LinearMap.range f) := by
  letI := torus_index_finite a b f hf
  exact Nat.card_pos

include a b hf in
theorem torus_index_dual_injective : Function.Injective f.dualMap := by
  intro u v huv
  apply LinearMap.ext
  intro m
  let n := Nat.card (M ⧸ LinearMap.range f)
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (torus_index_pos a b f hf).ne'
  have hm : n • m ∈ LinearMap.range f := by
    have he : (LinearMap.range f).mkQ (n • m) = 0 := by
      rw [map_nsmul]
      exact card_nsmul_eq_zero'
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mp he
  obtain ⟨x,hx⟩ := hm
  have he : u (f x) = v (f x) := DFunLike.congr_fun huv x
  rw [hx, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at he
  exact mul_left_cancel₀ hn he

variable [DecidableEq J]

include hf in
theorem torus_index_natAbs :
    (LinearMap.toMatrix a b f).det.natAbs = Nat.card (M ⧸ LinearMap.range f) := by
  letI := Module.Free.of_basis b
  letI := Module.Finite.of_basis b
  let c := a.map (LinearEquiv.ofInjective f hf)
  have h : LinearMap.toMatrix a b f = b.toMatrix ((↑) ∘ c) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Basis.toMatrix_apply, Function.comp_apply, c,
      Basis.map_apply, LinearEquiv.ofInjective_apply]
  rw [h, ← Basis.det_apply]
  exact Submodule.natAbs_det_basis_change b (LinearMap.range f) c

include hf in
theorem torus_index_det :
    |((LinearMap.toMatrix a b f).map (fun z => (z : ℝ))).det| =
      (Nat.card (M ⧸ LinearMap.range f) : ℝ) := by
  rw [← torus_index_natAbs a b f hf, ← Int.cast_det, Int.cast_natAbs, Int.cast_abs]

include hf in
theorem torus_index_transpose :
    |((LinearMap.toMatrix a b f).map (fun z => (z : ℝ))).transpose.det| =
      (Nat.card (M ⧸ LinearMap.range f) : ℝ) := by
  rw [Matrix.det_transpose, torus_index_det a b f hf]

theorem torus_index_dual_matrix :
    LinearMap.toMatrix b.dualBasis a.dualBasis f.dualMap =
      (LinearMap.toMatrix a b f).transpose := by
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, LinearMap.dualMap_apply,
    Basis.dualBasis_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]

include a b hf in
theorem torus_index_dual :
    Nat.card (Module.Dual ℤ L ⧸ LinearMap.range f.dualMap) =
      Nat.card (M ⧸ LinearMap.range f) := by
  rw [← torus_index_natAbs b.dualBasis a.dualBasis f.dualMap
    (torus_index_dual_injective a b f hf), torus_index_dual_matrix, Matrix.det_transpose,
    torus_index_natAbs a b f hf]

end Manin
