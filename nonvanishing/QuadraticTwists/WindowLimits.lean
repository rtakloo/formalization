import QuadraticTwists.DetectorVariance
import QuadraticTwists.WindowParts
import QuadraticTwists.WindowIntegral
import QuadraticTwists.WindowEdge

/-! # From a single prime estimate to the three detector weights -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Real Filter Topology MeasureTheory Finset Sieve

theorem edge_limit (D E : Twist) {a b z : ℝ} (ha : 0 < a) (hab : a < b)
    (k : ℕ) (l : Bool)
    (h : Tendsto (fun X => wm X D E (window X a b false) k) atTop (𝓝 z)) :
    Tendsto (fun X => wm X D E (window X a b l) k) atTop (𝓝 z) := by
  cases l
  · exact h
  · simpa only [sub_add_cancel,zero_add] using (window_edge D E ha hab k).add h

theorem window_limits (D E : Twist) {z : ℝ}
    (h : Tendsto (fun x => logPrefix D E x / Real.log x) atTop (𝓝 z)) :
    WindowMoments D E z := by
  have hi (a b : ℝ) (hab : a < b) (hb : b ≤ 2) :
      ∀ᶠ X in atTop, IntervalIntegrable (scaled X D E) volume a b :=
    (eventually_gt_atTop 1).mono fun _ hx => scaled_integrable D E hx hab hb
  constructor <;> intro a b ha hab hb l <;> apply edge_limit D E ha hab
  · refine (window_inv ha hab (scaled_uniform D E ha hab h) (hi a b hab hb)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hn (t : ℝ) (ht : t ∈ Set.Icc a b) := (ha.trans_le ht.1).ne'
    have hf (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt (fun u => 1/u) (-1/t^2) t := by
      simpa only [one_div] using (hasDerivAt_id' t).inv (hn t ht)
    have hg : ContinuousOn (fun t : ℝ => -1/t^2) (Set.Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun t ht => pow_ne_zero _ (hn t ht)
    rw [← window_parts D E hX hab hb hf hg,wm]
    refine sum_congr rfl fun p hp => ?_
    have ht := (ha.trans (show a < time X p from (mem_filter.mp hp).2.1)).ne'
    rw [pow_zero, mul_one, mul_assoc, mul_one_div_cancel ht, mul_one]
  · refine (window_one hab (scaled_uniform D E ha hab h) (hi a b hab hb)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    simpa [wm] using (window_parts D E hX hab hb (f := fun _ => 1) (g := fun _ => 0)
      (fun t _ => hasDerivAt_const t 1) continuousOn_const).symm
  · refine (window_id hab (scaled_uniform D E ha hab h) (hi a b hab hb)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    simpa only [wm,one_mul,sq,mul_assoc] using (window_parts D E hX hab hb
      (f := fun t => t) (g := fun _ => 1) (fun t _ => hasDerivAt_id' t) continuousOn_const).symm

end QuadraticTwists.Arithmetic.Joint
