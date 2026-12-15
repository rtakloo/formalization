import QuadraticTwists.WindowLimits

/-! Moving characters in §20.3. Integrate a cumulative jump sum starting
strictly after the left endpoint, so a uniform reciprocal-weighted estimate
suffices for every detector power. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Finset Real Filter Topology MeasureTheory

def partialSum (X : ℝ) (D E : Twist) (a t : ℝ) :=
  ∑ p ∈ primes (X^2), if a < time X p ∧ time X p ≤ t then wt D E p else 0

theorem partial_integrable (X a b : ℝ) (D E : Twist) :
    IntervalIntegrable (partialSum X D E a) volume a b := by
  let A (p : ℕ) (t : ℝ) := if a < time X p ∧ time X p ≤ t then wt D E p else 0
  have hi (p : ℕ) (_ : p ∈ primes (X^2)) : IntervalIntegrable (A p) volume a b := by
    by_cases h : a < time X p
    · simpa only [A,h,true_and] using jump_integrable a b (time X p) (wt D E p)
    · simp only [A,h,false_and,if_false]; exact intervalIntegrable_const
  have he : partialSum X D E a = ∑ p ∈ primes (X^2), A p := by funext t; rw [sum_apply]; rfl
  rw [he]
  exact IntervalIntegrable.sum _ hi

theorem abel (X : ℝ) (D E : Twist) {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Set.Icc a b)) :
    (∑ p ∈ window X a b false, wt D E p * f (time X p)) =
      f b * partialSum X D E a b - f a * partialSum X D E a a -
        ∫ t in a..b, g t * partialSum X D E a t := by
  let A (p : ℕ) (t : ℝ) :=
    g t * (if a < time X p ∧ time X p ≤ t then wt D E p else 0)
  have hi (p : ℕ) (_ : p ∈ primes (X^2)) : IntervalIntegrable (A p) volume a b := by
    by_cases h : a < time X p
    · simpa only [A,h,true_and] using (jump_integrable a b (time X p) (wt D E p)).continuousOn_mul
        (show ContinuousOn g (Set.uIcc a b) by rw [Set.uIcc_of_le hab.le]; exact hg)
    · simp only [A,h,false_and,if_false,mul_zero]; exact intervalIntegrable_const
  have he : (∫ t in a..b, g t * partialSum X D E a t) =
      ∑ p ∈ primes (X^2), ∫ t in a..b, A p t := by
    rw [← intervalIntegral.integral_finset_sum hi]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [partialSum,mul_sum]
  rw [he,partialSum,partialSum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,window,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : a < time X p
  · simpa only [A,Bool.false_eq_true,if_false,h,true_and] using
      jump_parts hab hf hg (time X p) (wt D E p)
  · simp [A,h]

variable {X : ℕ → ℝ} {D E : ℕ → Twist} {a b : ℝ}

theorem wm_limit (hx : Tendsto X atTop atTop) (ha : 0 < a) (hab : a < b)
    (hu : TendstoUniformlyOn (fun k => partialSum (X k) (D k) (E k) a)
      (fun t => 0*t) atTop (Set.Icc a b)) (l : Bool) (d : ℕ) :
    Tendsto (fun k => wm (X k) (D k) (E k) (window (X k) a b l) d) atTop (𝓝 0) := by
  have hf : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s : ℝ => s^d) ((d:ℝ) * t^(d-1)) t :=
    fun t _ => hasDerivAt_pow d t
  have hg : ContinuousOn (fun t : ℝ => (d:ℝ) * t^(d-1)) (Set.Icc a b) := by fun_prop
  have hi := window_integral hab hu (Eventually.of_forall fun k =>
    partial_integrable (X k) a b (D k) (E k)) _ _ hf hg
  simp only [← abel _ _ _ hab hf hg,zero_mul,intervalIntegral.integral_zero] at hi
  cases l
  · exact hi
  · have ht : Tendsto (fun k => wm (X k) (D k) (E k) (window (X k) a b true) d -
        wm (X k) (D k) (E k) (window (X k) a b false) d) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := |a|^d)).div_atTop
        ((tendsto_rpow_atTop ha).comp hx))
      filter_upwards [hx.eventually (eventually_gt_atTop 1)] with k hk
      rw [Real.norm_eq_abs]
      exact window_edge_bound _ _ hk _
    change Tendsto (fun k => wm (X k) (D k) (E k) (window (X k) a b false) d) atTop (𝓝 0) at hi
    simpa only [sub_add_cancel,zero_add] using ht.add hi

end QuadraticTwists.Arithmetic.Joint.VaryProjection
