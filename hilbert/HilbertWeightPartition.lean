import HilbertLocalWeights

/-! §23. The three low-conductor weights and the exact higher
weights give a nonnegative partition of the conductor cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical

theorem local_weight_nonneg (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) (p u : LocalLabel) :
    0 ≤ localWeight m x p u := by
  have he : x^(2*m) = |x|^(2*m) := by rw [pow_mul,pow_mul,sq_abs]
  have hp : 0 ≤ x^(2*m) := by rw [he]; positivity
  have h1 : x^(2*m) ≤ 1 := by
    rw [he]
    exact pow_le_one₀ (abs_nonneg x) hx
  have hm : 0 ≤ 1 - x := sub_nonneg.mpr (abs_le.mp hx).2
  have ha : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hb := sub_nonneg.mpr h1
  unfold localWeight
  split
  · refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split <;> positivity
  split <;> norm_num

theorem local_partition (m : ℕ) (x : ℝ) (p : LocalLabel) (R : ℕ) (hr : 1 ≤ R) :
    ∑ u ∈ localLabels R, localWeight m x p u = levelValue p.1 R := by
  by_cases hp : p.1 = 0
  · simp only [localWeight,hp,if_true,sum_add_distrib,sum_ite_eq',mem_labels,
      hr,Nat.zero_le,levelValue]
    ring
  simp only [localWeight,hp,if_false,sum_ite_eq',mem_labels,levelValue]

theorem local_outside (m : ℕ) (x : ℝ) (p u : LocalLabel) (R : ℕ)
    (hu : u ∈ localLabels R) (hp : p ∉ localLabels R) :
    localWeight m x p u = 0 := by
  have hn : p.1 ≠ 0 := by rw [mem_labels] at hp; omega
  have ne : u ≠ p := fun he => hp (he ▸ hu)
  simp [localWeight,hn,ne]

theorem local_diagonal (m : ℕ) {x r : ℝ} (hx : |x| ≤ r) (p : LocalLabel)
    (hp : admissibleLabel p) : 1 - r^(2*m) ≤ localWeight m x p p := by
  have hn := (abs_nonneg x).trans hx
  by_cases hc : p.1 = 0
  · have he : p = (0,true) := Prod.ext hc (hp hc)
    rw [he]
    simp only [localWeight,if_true,Prod.mk.injEq,zero_ne_one,false_and,if_false,add_zero]
    apply sub_le_sub_left
    rw [show x^(2*m) = |x|^(2*m) by rw [pow_mul,pow_mul,sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  simp only [localWeight,hc,if_false,if_true]
  exact sub_le_self _ (by positivity)

end QuadraticTwists.Hilbert.Hecke
