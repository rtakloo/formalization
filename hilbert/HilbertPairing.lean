import HilbertTraceDual

/-! §27. Identify the real dot product on embedded field elements
with the rational trace pairing. -/
namespace QuadraticTwists.Hilbert.Oscillation
open NumberField InfinitePlace
open scoped nonZeroDivisors Classical
variable {F : Type} [Field F] [NumberField F]

theorem arch_trace (hr : ∀ w : InfinitePlace F, IsReal w) (x : F) :
    (∑ w, arch hr x w) = (Algebra.trace ℚ F x : ℝ) := by
  let e : InfinitePlace F ≃ (F →+* ℂ) :=
    ⟨embedding,InfinitePlace.mk,mk_embedding,fun φ => embedding_mk_eq_of_isReal
      (isReal_mk_iff.mp (hr _))⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_ratCast]
  refine Eq.trans ?_ ((trace_eq_sum_embeddings ℂ (K := ℚ) (x := x)).symm.trans (by simp))
  refine Fintype.sum_equiv (e.trans RingHom.equivRatAlgHom) _ _ fun w => ?_
  exact embedding_of_isReal_apply (hr w) x

theorem dual_dot (hr : ∀ w : InfinitePlace F, IsReal w)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : F) :
    x ∈ groupOf (FractionalIdeal.dual ℤ ℚ I.val) ↔
      ∀ a ∈ groupOf I.val, ∃ n : ℤ, (n:ℝ) = ∑ w, arch hr x w * arch hr a w := by
  rw [dual_iff]
  refine forall_congr' fun a => forall_congr' fun _ => exists_congr fun n => ?_
  have h := arch_trace hr (x*a)
  simp only [arch,map_mul] at h
  unfold arch
  rw [h]
  norm_cast

end QuadraticTwists.Hilbert.Oscillation
