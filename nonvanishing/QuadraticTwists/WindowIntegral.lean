import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing to a limit in a partial summation formula

A uniform linear asymptotic for a family of cumulative functions on a
fixed interval suffices for differentiable weights. Only integrability
is required of the approximants, which may be step functions. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Filter Real MeasureTheory Set
open scoped Topology Interval

variable {ι : Type*} [Preorder ι] {a b c : ℝ} {F : ι → ℝ → ℝ}

private theorem window_product (hab : a < b)
    (hu : TendstoUniformlyOn F (fun t => c*t) atTop (Icc a b))
    (hi : ∀ᶠ X in atTop, IntervalIntegrable (F X) volume a b)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun X => ∫ t in a..b, g t * F X t) atTop
      (𝓝 (∫ t in a..b, g t * (c*t))) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hg' : ContinuousOn g [[a,b]] := by rwa [uIcc_of_le hab.le]
  have hlim : IntervalIntegrable (fun t => g t * (c*t)) volume a b :=
    (hg'.mul (continuous_const.mul continuous_id).continuousOn).intervalIntegrable
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε / 2 / ((|M|+1)*|b-a|)
  have hba := sub_pos.mpr hab
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [hi, Metric.tendstoUniformlyOn_iff.mp hu d hd] with X hX hdist
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hX.continuousOn_mul hg') hlim]
  have hb : ∀ t ∈ Ι a b, ‖g t * F X t - g t * (c*t)‖ ≤ (|M|+1)*d := by
    intro t ht
    rw [uIoc_of_le hab.le] at ht
    have ht' := Ioc_subset_Icc_self ht
    rw [← mul_sub, norm_mul]
    have h := hdist t ht'
    rw [dist_comm, dist_eq_norm] at h
    exact mul_le_mul ((hM t ht').trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
      h.le (norm_nonneg _) (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_lt ?_
  rw [mul_comm (|M|+1), mul_assoc]
  unfold d
  rw [div_mul_cancel₀ _ (by positivity)]
  exact half_lt_self hε

/-- Evaluate the limit of endpoint terms minus the integral of the
cumulative function times the derivative of a fixed weight. -/
theorem window_integral (hab : a < b)
    (hu : TendstoUniformlyOn F (fun t => c*t) atTop (Icc a b))
    (hi : ∀ᶠ X in atTop, IntervalIntegrable (F X) volume a b)
    (f g : ℝ → ℝ) (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun X => f b * F X b - f a * F X a - ∫ t in a..b, g t * F X t)
      atTop (𝓝 (∫ t in a..b, c * f t)) := by
  have ht := (((hu.tendsto_at (right_mem_Icc.mpr hab.le)).const_mul (f b)).sub
    ((hu.tendsto_at (left_mem_Icc.mpr hab.le)).const_mul (f a))).sub
      (window_product hab hu hi g hg)
  have hder (x : ℝ) (_ : x ∈ [[a,b]]) : HasDerivAt (fun y => c*y) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  have hf' : ∀ t ∈ [[a,b]], HasDerivAt f (g t) t := by rwa [uIcc_of_le hab.le]
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (v' := fun _ => c)
    hf' hder (hg.intervalIntegrable_of_Icc hab.le) intervalIntegrable_const
  simp only [mul_comm (f _) c] at he
  rw [he]
  exact ht

/-- Reciprocal weight on a positive interval. -/
theorem window_inv (ha : 0 < a) (hab : a < b)
    (hu : TendstoUniformlyOn F (fun t => c*t) atTop (Icc a b))
    (hi : ∀ᶠ X in atTop, IntervalIntegrable (F X) volume a b) :
    Tendsto (fun X => (1/b)*F X b - (1/a)*F X a - ∫ t in a..b, (-1/t^2)*F X t)
      atTop (𝓝 (c*log (b/a))) := by
  have hn (t : ℝ) (ht : t ∈ Icc a b) : t ≠ 0 := (ha.trans_le ht.1).ne'
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun u => 1/u) (-1/t^2) t := by
    simpa only [one_div] using (hasDerivAt_id' t).inv (hn t ht)
  have hg : ContinuousOn (fun t : ℝ => -1/t^2) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (hn t ht)
  have h := window_integral hab hu hi (fun t => 1/t) (fun t => -1/t^2) hf hg
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans hab)] at h
  exact h

/-- Constant weight. -/
theorem window_one (hab : a < b)
    (hu : TendstoUniformlyOn F (fun t => c*t) atTop (Icc a b))
    (hi : ∀ᶠ X in atTop, IntervalIntegrable (F X) volume a b) :
    Tendsto (fun X => F X b - F X a) atTop (𝓝 (c*(b-a))) := by
  have h := window_integral hab hu hi (fun _ => 1) (fun _ => 0)
    (fun t _ => hasDerivAt_const t 1) continuousOn_const
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm c] using h

/-- Linear weight. -/
theorem window_id (hab : a < b)
    (hu : TendstoUniformlyOn F (fun t => c*t) atTop (Icc a b))
    (hi : ∀ᶠ X in atTop, IntervalIntegrable (F X) volume a b) :
    Tendsto (fun X => b*F X b - a*F X a - ∫ t in a..b, F X t)
      atTop (𝓝 (c*((b^2-a^2)/2))) := by
  have h := window_integral hab hu hi (fun t => t) (fun _ => 1)
    (fun t _ => hasDerivAt_id' t) continuousOn_const
  rw [intervalIntegral.integral_const_mul c (fun t => t), integral_id] at h
  simpa only [one_mul] using h

end QuadraticTwists.Arithmetic.Joint
