import QuadraticTwists.BothMeasures

/-! # Bounded local tests and the ordinary count in Corollary 1.5

The comparison uses the unnormalized harmonic measure with the positive
part of the finite square-index observable. The test may vary with the
weight and may even vanish identically. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Finset Filter Topology Real

/-- The same error controls every finite subfamily. -/
theorem raw_test (F : Population) (N : ℕ) (h : ∀ i, 0 < weight F i)
    (s : Finset (Fin F.d)) (g : Fin F.d → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hg : ∀ i, |g i| ≤ C) :
    |(∑ i ∈ s, raw F N i * g i) - (∑ i ∈ s, g i) / F.d| ≤
      (delta F N + |c F * F.d - 1|) * C := by
  have hd : (0 : ℝ) < F.d := by exact_mod_cast F.positive
  have he : ∑ i, |raw F N i - 1/(F.d : ℝ)| ≤ delta F N + |c F * F.d - 1| := by
    refine (sum_le_sum (fun i _ => abs_sub_le (raw F N i) (c F) (1/(F.d : ℝ)))).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine add_le_add (raw_L1 F N h) (le_of_eq ?_)
    rw [mul_comm,← abs_of_pos hd,← abs_mul,abs_of_pos hd]
    congr 1
    field_simp
  rw [sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right he hc)
  rw [sum_mul]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => mul_nonneg (abs_nonneg _) hc))
  intro i _
  rw [show g i / F.d = 1/(F.d:ℝ) * g i by ring,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)

/-- Transfer a comparison between the successful and full weighted sums.
The density parameter is fixed. A common bound on the test is sufficient
to take the truncation limit after the weight limit. -/
theorem natural_test {X : ℕ → Population} (T : Inputs X)
    (s : ∀ k, Finset (Fin (X k).d)) (g : ∀ k, Fin (X k).d → ℝ)
    {C ρ : ℝ} (hc : 0 ≤ C) (hg : ∀ k i, |g k i| ≤ C)
    (hh : ∀ N : ℕ, Moments.Lower (fun k =>
      (∑ i ∈ s k, raw (X k) N i * g k i) - ρ * (∑ i, raw (X k) N i * g k i)) 0) :
    Moments.Lower (fun k => (∑ i ∈ s k, g k i) / (X k).d -
      ρ * ((∑ i, g k i)/(X k).d)) 0 := by
  have ht : Tendsto (fun N => error N * C + |ρ| * (error N * C)) atTop (𝓝 0) := by
    have h := error_limit.mul_const C
    simpa using h.add (h.const_mul |ρ|)
  refine Moments.lower_transfer tendsto_const_nhds ht hh ?_
  intro N
  filter_upwards [eventual_error T N] with k hk
  have hb : delta (X k) N + |c (X k) * (X k).d - 1| ≤ error N := by
    have hn : 0 ≤ delta (X k) N := Real.sqrt_nonneg _
    linarith [abs_nonneg (c (X k) * (X k).d - 1)]
  have ha := (raw_test (X k) N (T.pos k) (s k) (g k) hc (hg k)).trans
    (mul_le_mul_of_nonneg_right hb hc)
  have hfull := (raw_test (X k) N (T.pos k) univ (g k) hc (hg k)).trans
    (mul_le_mul_of_nonneg_right hb hc)
  have hρ := mul_le_mul_of_nonneg_left hfull (abs_nonneg ρ)
  rw [← abs_mul,mul_sub] at hρ
  linarith only [(abs_le.mp ha).2,(abs_le.mp hρ).1]

end QuadraticTwists.Arithmetic.Transfer
