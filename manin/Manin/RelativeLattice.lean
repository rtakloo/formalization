import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Countable.Basic

/-! Section 9. A chart for the rational lattice in the mixed group.
This is a homeomorphism of spaces, independent of the multiplication law. -/
namespace Manin

variable {T N G : Type*} [Group N] [Group G]
    [TopologicalSpace T] [TopologicalSpace N] [TopologicalSpace G]
    (e : T × N ≃ₜ G) {Γ : Subgroup N} {Δ : Subgroup G}
    (hlattice : ∀ a n, e (a,n) ∈ Δ ↔ n ∈ Γ)

noncomputable def relativeMixedLattice : T × Γ ≃ₜ Δ where
  toFun z := ⟨e (z.1,(z.2 : N)), (hlattice _ _).mpr z.2.property⟩
  invFun δ := ((e.symm (δ : G)).1, ⟨(e.symm (δ : G)).2, by
    apply (hlattice (e.symm (δ : G)).1 (e.symm (δ : G)).2).mp
    change e (e.symm (δ : G)) ∈ Δ
    rw [e.apply_symm_apply]
    exact δ.property⟩)
  left_inv := by
    rintro ⟨a,w⟩
    apply Prod.ext
    · exact congrArg (fun z : T × N => z.1) (e.symm_apply_apply (a,(w : N)))
    · apply Subtype.ext
      exact congrArg (fun z : T × N => z.2) (e.symm_apply_apply (a,(w : N)))
  right_inv := by
    intro δ
    apply Subtype.ext
    exact e.apply_symm_apply (δ : G)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have h : Continuous (fun δ : Δ => e.symm (δ : G)) :=
      e.symm.continuous.comp continuous_subtype_val
    exact h.fst.prodMk (h.snd.subtype_mk _)

include hlattice

theorem relativeMixedLattice_apply (a : T) (w : Γ) :
    (relativeMixedLattice e hlattice (a,w) : G) = e (a,(w : N)) := rfl

theorem relative_mixed_discrete [DiscreteTopology T] [DiscreteTopology Γ] :
    DiscreteTopology Δ :=
  (relativeMixedLattice e hlattice).symm.isEmbedding.discreteTopology

theorem relative_mixed_countable [Countable T] [Countable Γ] :
    Countable Δ :=
  (relativeMixedLattice e hlattice).symm.injective.countable

theorem relative_mixed_closed (hΓ : IsClosed (Γ : Set N)) :
    IsClosed (Δ : Set G) := by
  have he : (Δ : Set G) = (fun g => (e.symm g).2) ⁻¹' (Γ : Set N) := by
    ext g
    obtain ⟨⟨a,n⟩,rfl⟩ := e.surjective g
    change e (a,n) ∈ Δ ↔ (e.symm (e (a,n))).2 ∈ Γ
    rw [e.symm_apply_apply]
    exact hlattice a n
  rw [he]
  exact hΓ.preimage (continuous_snd.comp e.symm.continuous)

end Manin
