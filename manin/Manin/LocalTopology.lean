import Manin.LocalSquare
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! Lemma 6.2. The fibers of reduction and of reduction modulo the
square are clopen without a topology on the residue ring. -/

namespace Manin

open Set

variable {O k : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [CommRing k] [Finite k] {r : O →+* k} {π : O}

/-- Each fiber is a compact translate of the principal ideal. A preimage
of an arbitrary set has closed complement by finiteness. -/
theorem local_reduction_locallyConstant (hr : Function.Surjective r)
    (hker : ∀ x, r x = 0 ↔ π ∣ x) : IsLocallyConstant r := by
  have hf (t : k) : IsClosed {x | r x = t} := by
    obtain ⟨a, rfl⟩ := hr t
    have h : {x | r x = r a} = range (fun y : O => π * y + a) := by
      ext x
      rw [mem_setOf_eq, ← sub_eq_zero, ← map_sub, hker]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, (sub_eq_iff_eq_add.mp hy).symm⟩,
        fun ⟨y, hy⟩ => ⟨y, sub_eq_iff_eq_add.mpr hy.symm⟩⟩
    rw [h]
    exact (isCompact_range ((continuous_const.mul continuous_id).add continuous_const)).isClosed
  intro s
  have he : (r ⁻¹' s)ᶜ = ⋃ t : ↥(sᶜ), {x | r x = t.val} := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_setOf_eq]
    exact ⟨fun hx => ⟨⟨r x, hx⟩, rfl⟩, fun ⟨t, ht⟩ => ht.symm ▸ t.property⟩
  rw [← isClosed_compl_iff, he]
  exact isClosed_iUnion_of_finite fun t => hf t.val

theorem local_fiber_isClopen (hr : Function.Surjective r)
    (hker : ∀ x, r x = 0 ↔ π ∣ x) (t : k) : IsClopen {x | r x = t} :=
  (local_reduction_locallyConstant hr hker).isClopen_fiber t

variable [IsDomain O]

theorem local_square_locallyConstant (hr : Function.Surjective r) (hπ : π ≠ 0)
    (hker : ∀ x, r x = 0 ↔ π ∣ x) :
    IsLocallyConstant (Ideal.Quotient.mk (Ideal.span {π ^ 2})) := by
  have hk : RingHom.ker r = Ideal.span {π} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, hker]
  haveI := local_square_finite hπ hr hk
  apply local_reduction_locallyConstant (π := π ^ 2) Ideal.Quotient.mk_surjective
  intro x
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem local_square_isClopen (hr : Function.Surjective r) (hπ : π ≠ 0)
    (hker : ∀ x, r x = 0 ↔ π ∣ x) : IsClopen {x | π ^ 2 ∣ x} := by
  simpa only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using
    (local_square_locallyConstant hr hπ hker).isClopen_fiber 0

end Manin
