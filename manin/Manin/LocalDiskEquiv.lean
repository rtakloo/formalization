import Manin.LocalChart
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Lemma 6.2. Identify the centered disk with a tuple of elements
of the reduction kernel, keeping the normal coordinate first. -/
namespace Manin
open IsLocalRing

variable {O k : Type*} [CommRing O] [TopologicalSpace O] [Field k]

noncomputable def localDiskEquivOfKernel (r : O →+* k) (d : ℕ)
    (J : Ideal O) (hJ : RingHom.ker r = J) :
    ↥(localDiskDomain r d) ≃ₜ (Option (Fin (d - 1)) → J) where
  toFun q i := ⟨i.elim q.val.2 q.val.1, by
    rw [← hJ, RingHom.mem_ker]
    cases i with
    | none => exact q.property.2
    | some j => exact q.property.1 j (Set.mem_univ j)⟩
  invFun y := ⟨(fun i => (y (some i)).val, (y none).val), by
    have h (i) : r (y i) = 0 := by
      rw [← RingHom.mem_ker, hJ]
      exact (y i).property
    exact ⟨fun i _ => h (some i), h none⟩⟩
  left_inv _ := rfl
  right_inv y := by
    funext i
    cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    cases i with
    | none => exact continuous_subtype_val.snd
    | some j => exact (continuous_apply j).comp continuous_subtype_val.fst
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply (some i))).prodMk
      (continuous_subtype_val.comp (continuous_apply none))

noncomputable def localDiskEquiv (r : O →+* k) (d : ℕ) :
    ↥(localDiskDomain r d) ≃ₜ (Option (Fin (d - 1)) → RingHom.ker r) :=
  localDiskEquivOfKernel r d _ rfl

theorem local_disk_equiv_none (r : O →+* k) (d : ℕ) (q : ↥(localDiskDomain r d)) :
    (localDiskEquiv r d q none).val = q.val.2 := rfl

theorem local_disk_equiv_some (r : O →+* k) (d : ℕ) (q : ↥(localDiskDomain r d))
    (i : Fin (d - 1)) : (localDiskEquiv r d q (some i)).val = q.val.1 i := rfl

noncomputable def localResidueDiskEquiv (O : Type*) [CommRing O] [TopologicalSpace O]
    [IsLocalRing O] (d : ℕ) :
    ↥(localDiskDomain (residue O) d) ≃ₜ (Option (Fin (d - 1)) → maximalIdeal O) :=
  localDiskEquivOfKernel (residue O) d _ ker_residue

theorem local_residue_disk_equiv_none [IsLocalRing O] (d : ℕ)
    (q : ↥(localDiskDomain (residue O) d)) :
    (localResidueDiskEquiv O d q none).val = q.val.2 := rfl

theorem local_residue_disk_equiv_some [IsLocalRing O] (d : ℕ)
    (q : ↥(localDiskDomain (residue O) d)) (i : Fin (d - 1)) :
    (localResidueDiskEquiv O d q (some i)).val = q.val.1 i := rfl

end Manin
