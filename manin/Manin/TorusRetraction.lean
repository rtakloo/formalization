import Mathlib.Algebra.Exact
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Units.Equiv

/-! Lemma 8.2. A positive integral multiple of a retraction of the
character inclusion is Galois equivariant. The quotient in the
geometric Picard sequence is free, so one can start with an integral
splitting without equivariance. -/

namespace Manin

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

theorem torus_lattice_retract [Module.Projective ℤ P]
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (he : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    ∃ l : N →+ M, ∀ x, l (f x) = x := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let l := (he.splitInjectiveEquiv hg).symm (he.splitSurjectiveEquiv hf ⟨s,hs⟩)
  exact ⟨l.val.toAddMonoidHom,LinearMap.congr_fun l.property⟩

variable (Γ : Type*) [Group Γ] [Fintype Γ] [DistribMulAction Γ M] [DistribMulAction Γ N]

noncomputable def torusRetractSum (l : N →+ M) : N →+ M where
  toFun y := ∑ a : Γ, a • l (a⁻¹ • y)
  map_zero' := by simp
  map_add' := by
    intro y z
    simp only [smul_add, map_add, Finset.sum_add_distrib]

theorem torusRetractSum_equivariant (l : N →+ M) (a : Γ) (y : N) :
    torusRetractSum Γ l (a • y) = a • torusRetractSum Γ l y := by
  change (∑ b : Γ, b • l (b⁻¹ • a • y)) = a • (∑ b : Γ, b • l (b⁻¹ • y))
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun b => b • l (b⁻¹ • a • y)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (a * b) • l ((a * b)⁻¹ • a • y) = _
  rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]

theorem torus_lattice_power [Module.Projective ℤ P]
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (he : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (ha : ∀ (a : Γ) x, f (a • x) = a • f x) :
    ∃ l : N →+ M, (∀ (a : Γ) y, l (a • y) = a • l y) ∧
      ∀ x, l (f x) = Fintype.card Γ • x := by
  obtain ⟨l,hl⟩ := torus_lattice_retract f g he hf hg
  refine ⟨torusRetractSum Γ l,torusRetractSum_equivariant Γ l,fun x => ?_⟩
  change (∑ b : Γ, b • l (b⁻¹ • f x)) = _
  simp only [← ha, hl, smul_inv_smul, Finset.sum_const, Finset.card_univ]

end Manin
