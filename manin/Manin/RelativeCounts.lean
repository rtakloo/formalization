import Manin.ShellExceptional
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-! Proposition 9.2, Step 4. On the fixed finite affine cover, both
the level sets and the critical locus have codimension at least one.
The point-count bounds on each chart are inputs. No disjointness of
the charts is needed. -/

namespace Manin

variable {Z J : Type*} [Fintype Z] [Fintype J] {U : J → Set Z}

omit [Fintype Z] in
/-- A uniform bound on the intersections with the charts gives a global
bound, even when a point is counted in more than one chart. -/
theorem relative_cover_count (hcov : ∀ z, ∃ j, z ∈ U j) (E : Finset Z) {A : ℝ}
    (hcount : ∀ j, ((U j ∩ (E : Set Z)).ncard : ℝ) ≤ A) :
    (E.card : ℝ) ≤ (Fintype.card J : ℝ) * A := by
  classical
  let W := fun j => (U j ∩ (E : Set Z)).toFinset
  have hsub : E ⊆ Finset.univ.biUnion W := by
    intro z hz
    obtain ⟨j, hj⟩ := hcov z
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    exact Set.mem_toFinset.mpr ⟨hj, hz⟩
  have hW (j : J) : ((W j).card : ℝ) ≤ A := by
    simpa only [W, Set.ncard_eq_toFinset_card'] using hcount j
  calc
    _ ≤ ((∑ j, (W j).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ j, ((W j).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _j : J, A := Finset.sum_le_sum fun j _ => hW j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {p r : ℕ} {B : ℝ} (hp : 0 < p) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hZ : (p : ℝ) ^ r / 2 ≤ (Fintype.card Z : ℝ)) (hcov : ∀ z, ∃ j, z ∈ U j)

include hp hr hB hZ hcov

theorem relative_chart_fraction (E : Finset Z)
    (hE : ∀ j, ((U j ∩ (E : Set Z)).ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1)) :
    (E.card : ℝ) / Fintype.card Z ≤ (2 * (Fintype.card J : ℝ) * B) / p := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [mul_assoc (2 : ℝ)]
  refine shell_exceptional_fraction hp' (pow_pos hp' r)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card J)) hB) E ?_ hZ
  refine (relative_cover_count hcov E hE).trans_eq ?_
  rw [eq_div_iff hp'.ne', ← mul_assoc, mul_assoc _ ((p : ℝ) ^ (r - 1)),
    pow_sub_one_mul (Nat.one_le_iff_ne_zero.mp hr)]

theorem relative_level_fraction {Y : Type*} [DecidableEq Y] (L : Z → Y)
    (hL : ∀ j b, ({z ∈ U j | L z = b}.ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1)) (b : Y) :
    ((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z ≤
      (2 * (Fintype.card J : ℝ) * B) / p := by
  refine relative_chart_fraction hp hr hB hZ hcov _ (fun j => ?_)
  have hf : (↑(Finset.univ.filter (fun z => L z = b)) : Set Z) = {z | L z = b} := by
    ext z
    simp
  rw [hf]
  exact hL j b

theorem relative_counts (L : Z → ZMod p) (E : Finset Z)
    (hL : ∀ j b, ({z ∈ U j | L z = b}.ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1))
    (hE : ∀ j, ((U j ∩ (E : Set Z)).ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1)) :
    (∀ b, ((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z ≤
      (2 * (Fintype.card J : ℝ) * B) / p) ∧
    (E.card : ℝ) / Fintype.card Z ≤ (2 * (Fintype.card J : ℝ) * B) / p :=
  ⟨relative_level_fraction hp hr hB hZ hcov L hL,
    relative_chart_fraction hp hr hB hZ hcov E hE⟩

end Manin
