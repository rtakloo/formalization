import QuadraticTwists.ShortGaussian
import QuadraticTwists.SmallProductError
import QuadraticTwists.CrossCharacter

/-! # Theorem 20.3. Prime covariances and deleted Euler factors

For any subset of primes, the contribution of those dividing a moving
conductor of subpower growth is negligible on the variance scale. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Filter Topology Finset TraceError Joint Joint.ShortGaussian Joint.PrimeMoment
open QuadraticTwists.Exceptions
open scoped Classical

theorem deleted_bound (E : PrimeEstimates) :
    ∃ C : ℝ, ∀ k : ℝ, 2 ≤ log k → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ k →
      (∑ p ∈ q.primeFactors, 1/(p:ℝ)) ≤ log (B k) + C := by
  obtain ⟨C,_,hc⟩ := Typical.reciprocals E
  refine ⟨C+1/log 2,?_⟩
  intro k hk q hq h
  have hL : 0 < log k := by linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← sum_filter_add_sum_filter_not q.primeFactors (fun p : ℕ => (p:ℝ) ≤ log k),
    ← add_assoc]
  apply add_le_add
  · refine le_trans ?_ (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hc (log k) hk)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hl)),
      (Nat.mem_primeFactors.mp hp).1⟩
  calc
    _ ≤ ∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ (p:ℝ) ≤ log k), log p / (log k * log 2) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
      have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have h₃ : log k < (p:ℝ) := lt_of_not_ge (mem_filter.mp hp).2
      rw [div_le_div_iff₀ (by linarith) (by positivity),one_mul,mul_comm (log p)]
      exact mul_le_mul h₃.le (Real.log_le_log (by norm_num) h₂) h2.le (by positivity)
    _ ≤ log k / (log k * log 2) := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine le_trans ?_ ((Ratio.sum_log_primeFactors q hq.ne').trans
        (Real.log_le_log (by positivity) h))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
    _ = 1/log 2 := by field_simp

theorem deleted_limit (E : PrimeEstimates) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {q : ℕ → ℕ} (hp : ∀ n, 0 < q n) (hq : ∀ᶠ n in atTop, (q n:ℝ) ≤ k n) :
    Tendsto (fun n => (∑ p ∈ (q n).primeFactors, 1/(p:ℝ)) / B (k n)) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := deleted_bound E
  have hb := B_top.comp hk
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hb).add
    ((tendsto_const_nhds (x := C)).div_atTop hb)
  rw [add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hq,(Real.tendsto_log_atTop.comp hk).eventually (eventually_ge_atTop 2),
    hb.eventually (eventually_gt_atTop 0)] with n hq' hL hB
  change 0 < B (k n) at hB
  change ‖_‖ ≤ log (B (k n)) / B (k n) + C / B (k n)
  rw [Real.norm_of_nonneg (by positivity),← add_div]
  exact div_le_div_of_nonneg_right (h _ hL _ (hp n) hq') hB.le

/-- Uniform removal of primes dividing q, valid also on arbitrary moving subsets. -/
theorem delete_error {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {q : ℕ} (hq : 0 < q) (f g : ℕ → ℝ) (hb : ∀ p, |g p| ≤ 1/(p:ℝ))
    (he : ∀ p ∈ S, f p = if IsUnit (p : ZMod q) then g p else 0) :
    |∑ p ∈ S, f p - ∑ p ∈ S, g p| ≤ ∑ p ∈ q.primeFactors, 1/(p:ℝ) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ p ∈ S, if p ∈ q.primeFactors then 1/(p:ℝ) else 0) ?_ ?_
  · apply sum_le_sum
    intro p hp
    simp only [he p hp,ZMod.isUnit_iff_coprime,(hs p hp).coprime_iff_not_dvd]
    by_cases hd : p ∣ q
    · simpa [hd,Nat.mem_primeFactors,hs p hp,hq.ne'] using hb p
    simp [hd,Nat.mem_primeFactors]
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
    (fun _ _ _ => by positivity)

theorem moving_self (E : PrimeEstimates) (D : ℕ → Twist) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hq : Tendsto (fun n => log ((D n).q:ℝ) / log (k n)) atTop (𝓝 0)) :
    Tendsto (fun n => cov (supportSet P (k n)) (ShortGaussian.coeff (D n) (k n)) (ShortGaussian.coeff (D n) (k n)))
      atTop (𝓝 1) := by
  have hb : ∀ᶠ n in atTop, ((D n).q:ℝ) ≤ k n := by
    filter_upwards [hk.eventually (eventually_gt_atTop 1),hq.eventually_lt_const zero_lt_one]
      with n hl hn
    exact (Real.log_le_log_iff (Nat.cast_pos.mpr (D n).positive) (zero_lt_one.trans hl)).mp
      (by simpa using ((div_lt_iff₀ (Real.log_pos hl)).mp hn).le)
  have hd := deleted_limit E hk (fun n => (D n).positive) hb
  have hl := (reciprocal_limit E P hp).comp hk
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  have ht := hd.add (tendsto_iff_norm_sub_tendsto_zero.mp hl)
  rw [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [(B_top.comp hk).eventually (eventually_gt_atTop 0)] with n hn
  change 0 < B (k n) at hn
  rw [cov_eq _ _ _ hn]
  simp only [Real.norm_eq_abs]
  refine (abs_sub_le _ ((∑ p ∈ supportSet P (k n), 1/(p:ℝ)) / B (k n)) _).trans
    (add_le_add ?_ le_rfl)
  rw [← sub_div,abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  exact delete_error (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2)
    (D n).positive _ _ (fun p => le_of_eq (abs_of_nonneg (by positivity)))
    (fun p _ => by rw [wt,← sq,SecondStart.square_character])

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
