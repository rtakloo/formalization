import QuadraticTwists.CenterTest
import QuadraticTwists.HarmonicSmoothing

/-! # The missed absolute first moment in §10

Taking absolute values before averaging permits bounded local tests.
The approximation stays valid since the absolute value contracts
differences in the second moment.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Instance TraceError Real Finset Filter Topology Moments

theorem absolute_difference_sq (x y : ℝ) :
    (|x| - |y|)^2 ≤ (x-y)^2 := by
  rw [sub_sq,sub_sq,sq_abs,sq_abs]
  have h := le_abs_self (x*y)
  rw [abs_mul] at h
  linarith only [h]

/-- The smoothing estimates control absolute leakage under any law of
total mass one, with the same approximation cost as for the signed statistic. -/
theorem absolute_leakage_limit (J : ℕ → Instance) (μ : Weights J) (P : Finset ℕ)
    {a s : ℝ} {b Q : ℕ → ℝ} (h : Smoothing J μ P a b)
    (hQ : Tendsto Q atTop (𝓝 s)) (hs : ∀ᶠ k in atTop, (family J μ).second (stat J μ P a) k ≤ Q k) :
    Tendsto ((family J μ).leakage (event J μ b) (fun k i => |stat J μ P a k i|))
      atTop (𝓝 0) := by
  obtain ⟨e,he,he'⟩ := h.cost
  let W := fun j k i => |smoothV J μ P a j k i|
  refine (family J μ).sharp_leakage _ _ W (total_one J μ) ?_ he ?_
  · intro j
    obtain ⟨T,ht,hbad⟩ := h.typical j
    have hh : Tendsto (family J μ).total atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k => (total_one J μ k).symm
    refine (family J μ).leakage_tendsto_zero _ _ _ (tendsto_const_nhds (x := 2*(s+1) + 2*e j))
      ?_ hh hbad ht (Eventually.of_forall fun k i hi hi' => ?_)
    · filter_upwards [he' j,hs,hQ.eventually_lt_const (show s < s+1 by linarith)] with k hk hk' hq
      apply le_trans _ (add_le_add
        (mul_le_mul_of_nonneg_left (hk'.trans hq.le) (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)))
      unfold Family.second Family.mean
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      simp only [W,sq_abs]
      have hx := mul_nonneg ((family J μ).nonneg k i)
        (sq_nonneg (2*stat J μ P a k i - smoothV J μ P a j k i))
      linarith only [hx]
    · simpa only [W,abs_abs] using small_complement J μ P a b j T k i hi hi'
  · intro j
    filter_upwards [he' j] with k hk
    apply le_trans _ hk
    unfold Family.second Family.mean
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (absolute_difference_sq _ _) ((family J μ).nonneg k i)

/-- Return from the normalized probability to the Petersson sum. The
indicator of failure includes exactly the strict inequality at b k. -/
theorem missed_absolute (J : ℕ → Instance) (P : Finset ℕ) (b : ℕ → ℝ)
    (hω : ∀ k i, 0 < weight (J k).F i) (H : Petersson.Inputs)
    {δ M a : ℝ} (ha : 0 < a) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M * K (J k)^δ)
    (h : RawEstimates J (fun k => Transfer.tilted (J k).F 1 (hω k)) P a)
    (hs : Smoothing J (fun k => Transfer.tilted (J k).F 1 (hω k)) P a b) :
    Tendsto (fun k => mean (J k).F fun i => if i ∈ Transfer.thresholdSet (J k) (b k)
      then 0 else |(box (J k) P a).value i|) atTop (𝓝 0) := by
  let μ := fun k => Transfer.tilted (J k).F 1 (hω k)
  obtain ⟨U,hu,hc⟩ := conductor J hm hw hq
  obtain ⟨Q,hQ,hb⟩ := upper_square J μ P ha h hu hc
  have hg := Transfer.fixed_gram J H hw 0 0
  have ht : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using hg
  have hh := ht.mul (absolute_leakage_limit J μ P hs hQ hb)
  rw [mul_zero] at hh
  apply hh.congr
  intro k
  unfold Family.leakage Family.mean mean
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [family,μ,stat,event,Set.mem_setOf_eq,Transfer.thresholdSet,mem_filter,
    mem_univ,true_and,← mul_assoc,Transfer.scaled,Transfer.raw_one]

end QuadraticTwists.Arithmetic.Sieve
