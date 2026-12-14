import QuadraticTwists.MovingLocalized
import QuadraticTwists.MovingComparison
import QuadraticTwists.LogWindow

/-! # Finite interval inequality with a continuous local weight (§18) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError Finset Filter Topology Real Gaussian ShortGaussian MeasureTheory
open scoped Classical

def logWindow (J : ℕ → Instance) (I : Set ℝ) (k : ℕ) :=
  univ.filter fun t => (J k).X.central t ≠ 0 ∧ centralLog (J k) t ∈ I

def losses (J : ℕ → Instance) (P : Finset ℕ) (a ξ : ℝ) (k : ℕ) :=
  movingHigh J P a ξ k ∪ movingLow J P a ξ ξ k

theorem reach_window (J : ℕ → Instance) (P : Finset ℕ) (a ξ : ℝ) (k : ℕ)
    (t : Fin (J k).F.d) {I : Set ℝ} (hi : I.OrdConnected)
    (hu : (coord J P a).Z k t ∈ inset I ξ)
    (h : t ∉ losses J P a ξ k) (hv : ξ ≤ |(box (J k) P a).value t|) :
    t ∈ logWindow J I k := by
  have hl : ¬ ((J k).X.central t = 0 ∨ centralLog (J k) t < (coord J P a).Z k t - ξ) :=
    fun e => h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv,e⟩))
  obtain ⟨hn,he⟩ := not_or.mp hl
  refine mem_filter.mpr ⟨mem_univ _,hn,hi.out hu.1 hu.2 ⟨le_of_not_gt he,le_of_not_gt ?_⟩⟩
  exact fun e => h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hn,e⟩))

theorem window_inequality (J : ℕ → Instance) (P : Finset ℕ) (δ a : ℝ) {r ξ : ℝ}
    (hr : 0 < r) (hξ : 0 < ξ) (k : ℕ) {I : Set ℝ} (hi : I.OrdConnected)
    (w : Fin (J k).F.d → ℝ) (hw : ∀ t, 0 ≤ w t) :
    let A := univ.filter fun t => (coord J P a).Z k t ∈ inset I ξ
    2*r*(∑ t ∈ A, w t * (box (J k) P a).value t) -
      r^2*(∑ t ∈ A, w t * padded J P δ a k t) -
      (∑ t ∈ losses J P a ξ k, w t) - 2*r*ξ*(∑ t, w t) ≤
      ∑ t ∈ logWindow J I k, w t := by
  intro A
  rw [sub_le_iff_le_add,sub_le_iff_le_add,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  let U := logWindow J I k
  let V := losses J P a ξ k
  have hu : ∑ t ∈ A ∩ (U ∪ V), w t ≤ (∑ t ∈ U, w t) + (∑ t ∈ V, w t) := by
    refine (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun t _ _ => hw t)).trans ?_
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun t _ => hw t)
  have hv := sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (f := fun t => 2*r*ξ*w t) (fun t _ _ => mul_nonneg (by positivity) (hw t))
  rw [add_right_comm]
  refine le_trans ?_ (add_le_add hu hv)
  rw [show A ∩ (U ∪ V) = A.filter (· ∈ U ∪ V) by ext; simp,sum_filter (fun t => t ∈ U ∪ V) w,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  let v := (box (J k) P a).value t
  have hq : v^2 ≤ padded J P δ a k t := le_add_of_nonneg_right (le_max_right _ _)
  rw [show 2*r*(w t * v) - r^2*(w t*padded J P δ a k t) =
    (2*r*v-r^2*padded J P δ a k t)*w t by ring]
  by_cases h : t ∈ U ∪ V
  · rw [if_pos h]
    have hh : 2*r*v-r^2*padded J P δ a k t ≤ 1 := by
      nlinarith only [sq_nonneg (1-r*v),mul_le_mul_of_nonneg_left hq (sq_nonneg r)]
    exact (mul_le_of_le_one_left (hw t) hh).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (hw t)))
  · rw [if_neg h,zero_add]
    have hl : |v| < ξ := lt_of_not_ge fun e => h (mem_union_left _
      (reach_window J P a ξ k t hi (mem_filter.mp ht).2 (fun hv => h (mem_union_right _ hv)) e))
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (mul_nonneg (sq_nonneg r)
      ((sq_nonneg v).trans hq))).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self v).trans hl.le) (by positivity))) (hw t)

end QuadraticTwists.Arithmetic.Joint.LogTilt
