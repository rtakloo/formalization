import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.GroupTheory.Coset.Basic

/-! §29, v1 lines 6817–6828. The finite-group sixfold consequence of
triple-convolution support. This uses only a triple-product coset inclusion
and symmetry of the original subset; the reduction map and Lie-layer
lifting remain separate. -/

namespace Manin

open scoped Pointwise

variable {L G : Type*} [Group L] [Group G]

private theorem unitary_mem_triple {A : Set G} {z : G} (hz : z ∈ A ^ (3 : ℕ)) :
    ∃ x y w, x ∈ A ∧ y ∈ A ∧ w ∈ A ∧ x * y * w = z := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ] at hz
  obtain ⟨xy, hxy, w, hw, rfl⟩ := Set.mem_mul.mp hz
  rw [pow_two] at hxy
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hxy
  exact ⟨x, y, w, hx, hy, hw, rfl⟩

/-- If the cube of a selected part covers an entire left coset, the
quotient of two covered triples represents each element of the subgroup.
Symmetry lifts that quotient to six original elements. Normality of `H`
is needed upstream to establish the coset inclusion, not here. -/
theorem unitary_dyadic_sixfold_lift (red : L →* G) (S : Set L) (A : Set G)
    (H : Subgroup G) (a : G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hA : A ⊆ red '' S)
    (htriple : a ^ (3 : ℕ) • (H : Set G) ⊆ A ^ (3 : ℕ)) :
    (H : Set G) ⊆ red '' (S ^ (6 : ℕ)) := by
  intro h hh
  have hbase : a ^ (3 : ℕ) ∈ a ^ (3 : ℕ) • (H : Set G) := by
    apply (mem_leftCoset_iff _).mpr
    simpa using H.one_mem
  have htarget : a ^ (3 : ℕ) * h ∈ a ^ (3 : ℕ) • (H : Set G) := by
    apply (mem_leftCoset_iff _).mpr
    simpa using hh
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hx⟩ :=
    unitary_mem_triple (htriple hbase)
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, hy⟩ :=
    unitary_mem_triple (htriple htarget)
  obtain ⟨s₁, hs₁, rfl⟩ := hA hx₁
  obtain ⟨s₂, hs₂, rfl⟩ := hA hx₂
  obtain ⟨s₃, hs₃, rfl⟩ := hA hx₃
  obtain ⟨t₁, ht₁, rfl⟩ := hA hy₁
  obtain ⟨t₂, ht₂, rfl⟩ := hA hy₂
  obtain ⟨t₃, ht₃, rfl⟩ := hA hy₃
  let x := s₁ * s₂ * s₃
  let y := t₁ * t₂ * t₃
  have hxmem : x ∈ S ^ (3 : ℕ) := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    exact Set.mul_mem_mul (Set.mul_mem_mul hs₁ hs₂) hs₃
  have hymem : y ∈ S ^ (3 : ℕ) := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    exact Set.mul_mem_mul (Set.mul_mem_mul ht₁ ht₂) ht₃
  have hxinvmem : x⁻¹ ∈ S ^ (3 : ℕ) := by
    dsimp [x]
    rw [mul_inv_rev, mul_inv_rev]
    rw [← mul_assoc]
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    exact Set.mul_mem_mul (Set.mul_mem_mul (hsym s₃ hs₃) (hsym s₂ hs₂))
      (hsym s₁ hs₁)
  have hprod : x⁻¹ * y ∈ S ^ (6 : ℕ) := by
    change x⁻¹ * y ∈ S ^ (3 + 3 : ℕ)
    rw [pow_add]
    exact Set.mul_mem_mul hxinvmem hymem
  refine ⟨x⁻¹ * y, hprod, ?_⟩
  have hredx : red x = a ^ (3 : ℕ) := by simpa [x, map_mul] using hx
  have hredy : red y = a ^ (3 : ℕ) * h := by simpa [y, map_mul] using hy
  rw [map_mul, map_inv, hredx, hredy]
  simp

end Manin
