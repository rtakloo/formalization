import QuadraticTwists.Pair

/-! # Transferring a joint cutoff to two size events

An individual size condition can fail even when its mollified value is
large. The absolute first moment missed by that condition controls the
cost of the failure, without any independence assumption. -/

noncomputable section
open Finset Filter Topology
namespace QuadraticTwists

/-- Finite comparison at a common cutoff. Only a missed value on one of
the two coordinates needs to pay for each lost point. -/
theorem Row.cutoff_comparison (r : Row) (s t : Finset (Fin r.n)) {a : ℝ} (ha : 0 ≤ a) :
    r.prob a * a ≤ r.law.mass (s ∩ t) * a +
      r.law.avg (fun i => if i ∈ s then 0 else |r.v i|) +
      r.law.avg (fun i => if i ∈ t then 0 else |r.w i|) := by
  have he : univ.filter (fun i => i ∈ s ∩ t) = s ∩ t := by ext; simp
  rw [← he]
  simp only [Row.prob, Row.good, Law.mass, Law.avg, sum_filter, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hμ := r.law.nonneg i
  by_cases hi : a ≤ min |r.v i| |r.w i|
  · rw [if_pos hi]
    obtain ⟨hv, hw⟩ := le_min_iff.mp hi
    by_cases hs : i ∈ s
    · by_cases ht : i ∈ t
      · simp [hs, ht]
      · simpa [hs, ht] using mul_le_mul_of_nonneg_left hw hμ
    · have ht : 0 ≤ r.law.w i * (if i ∈ t then 0 else |r.w i|) :=
        mul_nonneg hμ (by split <;> simp)
      simpa [hs] using (mul_le_mul_of_nonneg_left hv hμ).trans
        (le_add_of_nonneg_right ht)
  · rw [if_neg hi, zero_mul]
    have h0 : 0 ≤ (if i ∈ s ∩ t then r.law.w i else 0) := by split <;> simp [hμ]
    exact add_nonneg (add_nonneg (mul_nonneg h0 ha) (mul_nonneg hμ (by split <;> simp)))
      (mul_nonneg hμ (by split <;> simp))

/-- Joint size follows from the projected moments and vanishing missed
absolute first moments for the two size events separately. -/
theorem PairData.joint_size {R : ℕ → Row} (H : PairData R)
    (s t : ∀ k, Finset (Fin (R k).n))
    (hv : Tendsto (fun k => (R k).law.avg (fun i => if i ∈ s k then 0 else |(R k).v i|))
      atTop (𝓝 0))
    (hw : Tendsto (fun k => (R k).law.avg (fun i => if i ∈ t k then 0 else |(R k).w i|))
      atTop (𝓝 0)) :
    1 / 10^16 ≤ liminf (fun k => (R k).law.mass (s k ∩ t k)) atTop := by
  obtain ⟨a, ha, h⟩ := H.positive_threshold
  rw [le_liminf_iff (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k => (R k).law.mass_le_one (s k ∩ t k))).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k =>
        (R k).law.mass_nonneg (s k ∩ t k)))]
  intro p hp
  have hgap : 0 + 0 < (1 / 10^16 - p) * a := by
    rw [zero_add]
    exact mul_pos (sub_pos.mpr hp) ha
  filter_upwards [h, (hv.add hw).eventually_lt_const hgap] with k hk he
  apply lt_of_mul_lt_mul_right _ ha.le
  linarith only [he, mul_lt_mul_of_pos_right hk ha,
    (R k).cutoff_comparison (s k) (t k) ha.le]

end QuadraticTwists
