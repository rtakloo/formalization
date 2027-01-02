import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Provisional A152. arXiv:2612.37749v1, §28, lines 6535–6543 and 6653–6667.
The length of a layer forces two consecutive spans to agree. The application
requires the adjoint endomorphism algebra, the bounds on products of generators
and the bounded nonzero scalar multiples of the ratios. The geometric
obstruction to stability and the integral wedge and height estimates remain open. -/

namespace Manin

open Module Submodule
open scoped Pointwise

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- Left multiplication by a unit in a finite-dimensional unital subspace closed
under products is onto. The preimage of the identity supplies the inverse. -/
theorem unitary_whole_span_unit (S : Submodule F A) (hone : 1 ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (u : Aˣ) (hu : (u : A) ∈ S) :
    (↑u⁻¹ : A) ∈ S ∧ S.map (LinearMap.mulLeft F (u : A)) = S ∧
      S.map (LinearMap.mulLeft F (↑u⁻¹ : A)) = S := by
  let L : S →ₗ[F] S := (LinearMap.mulLeft F (u : A)).restrict (hmul _ hu)
  have hinj : Function.Injective L := by
    intro x y h
    have hxy : (u : A) * x.val = (u : A) * y.val := congrArg Subtype.val h
    apply Subtype.ext
    simpa only [u.inv_mul_cancel_left] using congrArg (fun z : A ↦ (↑u⁻¹ : A) * z) hxy
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj ⟨1, hone⟩
  have hv' : (u : A) * v.val = 1 := congrArg Subtype.val hv
  have hinv : (↑u⁻¹ : A) ∈ S := by
    have heq : v.val = (↑u⁻¹ : A) := by
      rw [← u.inv_mul_cancel_left v.val, hv', mul_one]
    exact heq ▸ v.property
  refine ⟨hinv, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact hmul _ hu _ hy
  · intro x hx
    exact mem_map.mpr ⟨_, hmul _ hinv _ hx, u.mul_inv_cancel_left x⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact hmul _ hinv _ hy
  · intro x hx
    exact mem_map.mpr ⟨_, hmul _ hu _ hx, u.inv_mul_cancel_left x⟩

/-- Among the first `finrank F A + 1` nested generator sets containing the
identity, some consecutive pair spans the same algebra. A nonzero scalar multiple
in the larger set suffices for both left actions to preserve this algebra. -/
theorem unitary_whole_stable_span [Nontrivial A] (G : ℕ → Set A) (hone : 1 ∈ G 0)
    (hnested : ∀ k < finrank F A, G k ⊆ G (k + 1))
    (hprod : ∀ k < finrank F A, G k * G k ⊆ G (k + 1)) :
    ∃ k < finrank F A, let S := span F (G k)
      S = span F (G (k + 1)) ∧ 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧
        ∀ u : Aˣ, (∃ c : F, c ≠ 0 ∧ c • (u : A) ∈ G (k + 1)) →
          (u : A) ∈ S ∧ (↑u⁻¹ : A) ∈ S ∧ S.map (LinearMap.mulLeft F (u : A)) = S ∧
            S.map (LinearMap.mulLeft F (↑u⁻¹ : A)) = S := by
  have hstart : 1 ∈ span F (G 0) := subset_span hone
  have hpos : 0 < finrank F (span F (G 0)) :=
    finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, hstart⟩, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
  have hstable : ∃ k < finrank F A, span F (G k) = span F (G (k + 1)) := by
    by_contra h
    have hgrowth : ∀ k ≤ finrank F A, k < finrank F (span F (G k)) := by
      intro k hk
      induction k with
      | zero => exact hpos
      | succ k ih =>
        have hk' : k < finrank F A := hk
        have hlt := lt_of_le_of_ne (span_mono (R := F) (hnested k hk'))
          (fun he ↦ h ⟨k, hk', he⟩)
        exact (Nat.succ_le_of_lt (ih hk'.le)).trans_lt (finrank_lt_finrank_of_lt hlt)
    exact (not_le_of_gt (hgrowth _ le_rfl)) (finrank_le _)
  obtain ⟨k, hk, heq⟩ := hstable
  have hidentity : 1 ∈ span F (G k) := by
    clear heq
    induction k with
    | zero => exact hstart
    | succ k ih =>
      exact span_mono (hnested k (Nat.lt_of_succ_lt hk)) (ih (Nat.lt_of_succ_lt hk))
  have hmul : ∀ x ∈ span F (G k), ∀ y ∈ span F (G k), x * y ∈ span F (G k) := by
    intro x hx y hy
    have hxy := mul_mem_mul hx hy
    rw [span_mul_span] at hxy
    rw [heq]
    exact span_mono (hprod k hk) hxy
  refine ⟨k, hk, heq, hidentity, hmul, ?_⟩
  rintro u ⟨c, hc, hcu⟩
  have hu : (u : A) ∈ span F (G k) := by
    rw [heq]
    exact (Submodule.smul_mem_iff _ hc).mp (subset_span hcu)
  exact ⟨hu, unitary_whole_span_unit _ hidentity hmul u hu⟩

end Manin
