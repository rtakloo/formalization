import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Lemma 7.1. Transfer compactness from the quotient of the
norm-one subgroup by the rational points to the kernel of the
logarithm on the adelic quotient. -/
namespace Manin

variable {A B L : Type*} [CommGroup A] [CommGroup B] [Group L]
    [TopologicalSpace A] [TopologicalSpace B]

theorem torus_kernel_compact (q : A →* B) (ℓ : B →* L)
    (hc : Continuous q) (hs : Function.Surjective q)
    (hk : CompactSpace ((ℓ.comp q).ker ⧸ (q.ker.comap (ℓ.comp q).ker.subtype))) :
    CompactSpace ℓ.ker := by
  let H := (ℓ.comp q).ker
  let D := q.ker.comap H.subtype
  let f : H →* ℓ.ker := (q.comp H.subtype).codRestrict ℓ.ker (fun a => a.property)
  have hd : D ≤ f.ker := by
    intro x hx
    apply Subtype.ext
    exact hx
  let g := QuotientGroup.lift D f hd
  have hg : Continuous g := by
    apply (QuotientGroup.isQuotientMap_mk D).continuous_iff.mpr
    exact (hc.comp continuous_subtype_val).subtype_mk (fun a : H => a.property)
  have hsur : Function.Surjective g := by
    intro b
    obtain ⟨a,ha⟩ := hs b.val
    have hm : a ∈ H := by
      change ℓ (q a) = 1
      rw [ha]
      exact b.property
    exact ⟨QuotientGroup.mk (⟨a,hm⟩ : H),Subtype.ext ha⟩
  haveI : CompactSpace (H ⧸ D) := hk
  exact isCompact_univ_iff.mp (hsur.range_eq ▸ isCompact_range hg)

end Manin
