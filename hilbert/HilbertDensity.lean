import QuadraticTwists.Hilbert

/-! Section 28. Along an arbitrary admissible weight sequence, x is the
normalized mollified value ML_S/H. The weights include the fixed test.
No normalization of their total mass or positivity of B₊ is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Moments
variable {ι : Type*}

/-- The tangent inequality charges the discarded first moment in absolute value. -/
theorem tangent (s : Finset ι) (w x : ι → ℝ) (hit : ι → Prop)
    [DecidablePred hit] (hw : ∀ i ∈ s, 0 ≤ w i) (c : ℝ) (hc : 0 ≤ c) :
    2*c*((∑ i ∈ s, w i*x i) - ∑ i ∈ s, w i*(if hit i then 0 else |x i|)) -
      c^2*(∑ i ∈ s, w i*x i^2) ≤ ∑ i ∈ s, w i*(if hit i then 1 else 0) := by
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := hw i hi
  by_cases hh : hit i
  · simp only [if_pos hh]
    nlinarith only [mul_nonneg h (sq_nonneg (1-c*x i))]
  · simp only [if_neg hh]
    have he := mul_le_mul_of_nonneg_left (le_abs_self (x i)) h
    have hn := mul_nonneg (sq_nonneg c) (mul_nonneg h (sq_nonneg (x i)))
    nlinarith only [hn,mul_le_mul_of_nonneg_left he hc]

/-- The fixed-test conclusion of §28 from the normalized moment estimates
and the small-value bound. The test and θ are fixed before taking the limit. -/
theorem fixed_test (s : ℕ → Finset ι) (w x : ℕ → ι → ℝ) (hit : ℕ → ι → Prop)
    [∀ k, DecidablePred (hit k)] {θ B : ℝ} (ht : 0 < θ)
    (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i)
    (h1 : Tendsto (fun k => ∑ i ∈ s k, w k i*x k i) atTop (𝓝 B))
    (h2 : Tendsto (fun k => ∑ i ∈ s k, w k i*x k i^2) atTop (𝓝 (2*B*(1+θ)/θ)))
    (hs : Tendsto (fun k => ∑ i ∈ s k, w k i*(if hit k i then 0 else |x k i|))
      atTop (𝓝 0)) :
    Lower (fun k => ∑ i ∈ s k, w k i*(if hit k i then 1 else 0)) (B/2*θ/(1+θ)) := by
  let c := θ/(2*(1+θ))
  have h := ((h1.sub hs).const_mul (2*c)).sub (h2.const_mul (c^2))
  have e : 2*c*(B-0)-c^2*(2*B*(1+θ)/θ) = B/2*θ/(1+θ) := by
    unfold c
    field_simp
    ring
  rw [e] at h
  intro p hp
  filter_upwards [h.eventually_const_lt hp] with k hk
  exact hk.trans_le (tangent (s k) (w k) (x k) (hit k) (hw k) c (by unfold c; positivity))

end QuadraticTwists.Hilbert.Density
