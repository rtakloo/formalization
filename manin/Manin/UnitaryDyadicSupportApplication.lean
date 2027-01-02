import Manin.UnitaryDyadicCosetCount
import Manin.UnitaryDyadicSupportLift

/-! Provisional A200. §29, v1 lines 6817–6828. Combine the finite-group
support, largest-coset count and sixfold lift. The finite reduction map,
its image-size bound, the group-order and index bounds, and Proposition
29.1's triple estimate remain independent inputs. This does not perform
the later Lie-layer lifting. -/

namespace Manin

open Finset Real
open scoped Classical Pointwise

variable {L G : Type} [Group L] [Group G] [Fintype G] [DecidableEq G]

/-- A nonempty symmetric source set has a largest occupied reduction coset.
The strict quantitative condition makes its cube cover that whole coset,
and symmetry lifts the quotient of two triples to six source elements. -/
theorem unitary_dyadic_support_sixfold (red : L →* G) (source : Finset L)
    (H : Subgroup G) [H.Normal] {q C M n : ℝ}
    (hone : (1 : L) ∈ source)
    (hsym : ∀ s ∈ source, s⁻¹ ∈ source)
    (htriple : UnitaryDyadicTriple q H)
    (hq : 2 ≤ q) (hC : 0 < C) (hM : 0 < M)
    (hG : (Fintype.card G : ℝ) ≤ C * q ^ n)
    (hred : q ^ (n - 1 / 6) ≤ ((source.image red).card : ℝ))
    (hindex : (H.index : ℝ) ≤ M)
    (hlarge : 16 * (C * M) ^ (6 : ℕ) < q) :
    (H : Set G) ⊆ red '' ((source : Set L) ^ (6 : ℕ)) := by
  let S : Finset G := source.image red
  have hS : S.Nonempty := by
    refine ⟨red 1, ?_⟩
    exact Finset.mem_image.mpr ⟨1, hone, rfl⟩
  obtain ⟨a, hA, hmax⟩ := unitary_dyadic_largest_coset H S hS
  let A : Finset G := unitaryDyadicCosetPart H S a
  have hcoset : ∀ x ∈ A, x ∈ a • (H : Set G) := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hcount : S.card ≤ H.index * A.card :=
    unitary_dyadic_coset_count H S a hmax
  have hAsize : q ^ (n - 1 / 6) ≤ M * (A.card : ℝ) := by
    calc
      q ^ (n - 1 / 6) ≤ (S.card : ℝ) := hred
      _ ≤ (H.index : ℝ) * (A.card : ℝ) := by
        exact_mod_cast hcount
      _ ≤ M * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right hindex (Nat.cast_nonneg _)
  have hsupport : a ^ (3 : ℕ) • (H : Set G) ⊆ (A : Set G) ^ (3 : ℕ) :=
    unitary_dyadic_triple_coset_of_rate H A a hA hcoset htriple
      hq hC hM hG hAsize hlarge
  have hAimage : (A : Set G) ⊆ red '' (source : Set L) := by
    intro x hx
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp
      (show x ∈ S from (Finset.mem_filter.mp hx).1)
    exact ⟨s, hs, heq⟩
  exact unitary_dyadic_sixfold_lift red (source : Set L) (A : Set G) H a
    (fun s hs ↦ hsym s hs) hAimage hsupport

end Manin
