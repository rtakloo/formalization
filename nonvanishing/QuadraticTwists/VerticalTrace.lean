import QuadraticTwists.BothMeasures

/-! # Full-family ordinary averages at fixed Hecke indices

Use the square-index approximation to the harmonic-to-ordinary density
and Petersson orthogonality, as in the transfer argument in §11.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Sieve TraceError Finset Real Filter Topology

/-- The limiting ordinary average of the r-th normalized coefficient
for a fixed positive index r. -/
def target (r : ℕ) := if IsSquare r then 1 / Real.sqrt (r:ℝ) else 0

theorem trace_variance (J : Instance) (h : ∀ i, 0 < weight J.F i) (r N : ℕ) :
    |mean J.F (fun i => observable J.F N i * eigen J.F i r) -
      mean J.F (fun i => W J.F i * eigen J.F i r)| ≤
      √(variance J.F N * trace J r r) := by
  apply Real.abs_le_sqrt
  unfold variance trace mean
  rw [← sum_sub_distrib]
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (h i).le (sq_nonneg _)
  · exact fun i _ => mul_nonneg (h i).le (mul_self_nonneg _)
  · intro i _
    ring

theorem nonsquare_observable (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (r : ℕ) (hr : 0 < r)
    (hn : ¬ IsSquare r) (N : ℕ) :
    Tendsto (fun k => mean (J k).F (fun i =>
      observable (J k).F N i * eigen (J k).F i r)) atTop (𝓝 0) := by
  have h (m : ℕ) : Tendsto (fun k => u m * trace (J k) ((m+1)^2) r) atTop (𝓝 0) := by
    have hne : r ≠ (m+1)^2 := fun he => hn ⟨m+1,he.trans (sq _)⟩
    have ht := (fixed_trace J H hw ((m+1)^2) r (by positivity) hr).const_mul (u m)
    rw [if_neg hne,mul_zero] at ht
    exact ht
  have hu := tendsto_finset_sum (range N) (fun m _ => h m)
  rw [sum_const_zero] at hu
  apply hu.congr
  intro k
  unfold trace mean observable index
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => by ring


theorem nonsquare_limit (J : ℕ → Instance) (T : Inputs (fun k => (J k).F))
    (H : Petersson.Inputs) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (r : ℕ) (hr : 0 < r) (hn : ¬ IsSquare r) :
    Tendsto (fun k => mean (J k).F (fun i => W (J k).F i * eigen (J k).F i r))
      atTop (𝓝 0) := by
  have hv : Tendsto (fun N => √(Z - partialZ N)) atTop (𝓝 0) := by
    simpa only [sub_self,sqrt_zero] using (Z_limit.const_sub Z).sqrt
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N,hN⟩ := (hv.eventually_lt_const (half_pos he)).exists
  have ht := fixed_trace J H hw r r hr hr
  rw [if_pos rfl] at ht
  have hu := ((mean_square T N).mul ht).sqrt
  rw [mul_one] at hu
  filter_upwards [hu.eventually_lt_const hN,Metric.tendsto_nhds.mp
    (nonsquare_observable J H hw r hr hn N) _ (half_pos he)] with k hk hk'
  apply lt_of_le_of_lt (dist_triangle _
    (mean (J k).F (fun i => observable (J k).F N i * eigen (J k).F i r)) _)
  have h := (trace_variance (J k) (T.pos k) r N).trans_lt hk
  rw [dist_comm,Real.dist_eq]
  exact (add_lt_add h hk').trans_eq (add_halves ε)

theorem fixed_W_limit (J : ℕ → Instance) (T : Inputs (fun k => (J k).F))
    (H : Petersson.Inputs) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (r : ℕ) (hr : 0 < r) :
    Tendsto (fun k => mean (J k).F (fun i => W (J k).F i * eigen (J k).F i r))
      atTop (𝓝 (target r)) := by
  unfold target
  split
  · rename_i h
    obtain ⟨m,rfl⟩ := h
    cases m with
    | zero => simp at hr
    | succ m =>
      rw [← sq,Nat.cast_pow,Real.sqrt_sq (by positivity),Nat.cast_add,Nat.cast_one]
      exact mixed_limit T m
  · exact nonsquare_limit J T H hw r hr (by assumption)


/-- The ordinary trace from Petersson and the weight comparison.
For nonsquares, no Eichler–Selberg estimate beyond the square indices
of the comparison input is needed. -/
theorem vertical_trace (J : ℕ → Instance) (T : Inputs (fun k => (J k).F))
    (H : Petersson.Inputs) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (r : ℕ) (hr : 0 < r) :
    Tendsto (fun k => (∑ i, eigen (J k).F i r) / (J k).F.d) atTop (𝓝 (target r)) := by
  have ht := (fixed_W_limit J T H hw r hr).div (dimension T) one_ne_zero
  rw [div_one] at ht
  apply ht.congr
  intro k
  have hc : 0 < c (J k).F := div_pos (by norm_num) (height_pos _)
  unfold mean
  simp only [Pi.div_apply,← mul_assoc, wm _ (T.pos k),← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

end QuadraticTwists.Arithmetic.Transfer
