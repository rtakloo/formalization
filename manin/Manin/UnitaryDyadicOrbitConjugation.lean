import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

/-! Provisional A204, §29 (v1 lines 6860–6867).

A word for a kernel element can be conjugated by a bounded word for a lift.
The source set is symmetric, so the reverse inverse word also uses source
letters. The actual reduction, kernel embedding and action lifts are inputs.
-/

namespace Manin

/-- A multiplicative word of at most `B` letters from `S`. -/
def UnitaryBoundedMulWord {E : Type*} [Group E]
    (S : Set E) (B : ℕ) (x : E) : Prop :=
  ∃ w : List E, w.length ≤ B ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = x

/-- Concatenation adds multiplicative word lengths. -/
theorem unitary_bounded_mul_word_mul
    {E : Type*} [Group E] (S : Set E) {B C : ℕ} {x y : E}
    (hx : UnitaryBoundedMulWord S B x)
    (hy : UnitaryBoundedMulWord S C y) :
    UnitaryBoundedMulWord S (B + C) (x * y) := by
  obtain ⟨u, hu, hSu, hprod_u⟩ := hx
  obtain ⟨w, hw, hSw, hprod_w⟩ := hy
  refine ⟨u ++ w, ?_, ?_, ?_⟩
  · simpa using Nat.add_le_add hu hw
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hSu s hs
    · exact hSw s hs
  · simp [hprod_u, hprod_w]

/-- Conjugating a `B`-letter word by an `L`-letter word uses at most
`B + 2L` letters, with the order of the inverse word reversed. -/
theorem unitary_bounded_mul_word_conjugate
    {E : Type*} [Group E] (S : Set E) (B L : ℕ)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (x y : E)
    (hx : UnitaryBoundedMulWord S B x)
    (hy : UnitaryBoundedMulWord S L y) :
    UnitaryBoundedMulWord S (B + 2 * L) (y * x * y⁻¹) := by
  obtain ⟨u, hu, hSu, hprod_u⟩ := hy
  obtain ⟨w, hw, hSw, hprod_w⟩ := hx
  refine ⟨u ++ w ++ (u.map fun s => s⁻¹).reverse, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_map]
    omega
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact hSu s hs
      · exact hSw s hs
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact hsym z (hSu z hz)
  · rw [List.prod_append, List.prod_append, ← List.prod_inv_reverse,
      hprod_u, hprod_w]

/-- A uniform root-line word bound is transported through all prescribed
linear orbit actions whose lifts have uniformly bounded source words. -/
theorem unitary_orbit_conjugation_word
    {F V E H : Type*} [Field F] [AddCommGroup V] [Module F V] [Group E]
    (S : Set E) (B L : ℕ) (κ : V → E) (v₀ : V)
    (action : H → V →ₗ[F] V) (lift : H → E)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hbase : ∀ t : F, UnitaryBoundedMulWord S B (κ (t • v₀)))
    (hlift : ∀ h : H, UnitaryBoundedMulWord S L (lift h))
    (hconj : ∀ (h : H) (v : V),
      lift h * κ v * (lift h)⁻¹ = κ (action h v))
    (h : H) (t : F) :
    UnitaryBoundedMulWord S (B + 2 * L) (κ (t • action h v₀)) := by
  have hword := unitary_bounded_mul_word_conjugate S B L hsym
    (κ (t • v₀)) (lift h) (hbase t) (hlift h)
  rw [hconj h (t • v₀), map_smul] at hword
  exact hword

end Manin
