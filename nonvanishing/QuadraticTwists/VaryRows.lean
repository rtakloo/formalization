import QuadraticTwists.SmallProductCovariance

/-! # Short sums on the common unramified primes in Theorem 20.3 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryRows
open Sieve Real Filter Topology Finset TraceError ShortGaussian PrimeMoment Sieve.SmallProduct
open scoped Classical

def trim (R : Pair) (P : Finset ℕ) :=
  supportSet P (K (first R)) \ (R.D₁.q * R.D₂.q).primeFactors

theorem remove (S T : Finset ℕ) (D E : Twist) {k : ℝ} (hb : 0 < B k) :
    |cov (S \ T) (ShortGaussian.coeff D k) (ShortGaussian.coeff E k) - cov S (ShortGaussian.coeff D k) (ShortGaussian.coeff E k)| ≤
      (∑ p ∈ T, 1/(p:ℝ))/B k := by
  unfold cov
  rw [show S \ T = S \ (S ∩ T) by ext; simp, sum_sdiff_eq_sub inter_subset_left,
    sub_right_comm,sub_self,zero_sub,abs_neg,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S))
    (fun p _ _ => by positivity : ∀ p ∈ T, p ∉ S ∩ T → 0 ≤ 1/(p:ℝ)/B k))
  apply sum_le_sum
  intro p _
  rw [abs_mul,← scale_sq hb.le]
  exact (mul_le_mul (scale_bound _ _ _) (scale_bound _ _ _) (abs_nonneg _) (by unfold scale; positivity)).trans_eq (sq _).symm

theorem cost_all (P : Finset ℕ) :
    ∀ᶠ k in atTop, ∀ D : Twist, 2 * (∑ p ∈ supportSet P k, |ShortGaussian.coeff D k p|) ≤ k^2 := by
  filter_upwards [B_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop (4:ℝ),
    rate_zero.eventually_lt_const zero_lt_one] with k hb hk hr
  intro D
  have hY : Y k ≤ k := rpow_le_self_of_one_le (by linarith) hr.le
  have hcard : ((supportSet P k).card:ℝ) ≤ k+1 := by
    have hsub : supportSet P k ⊆ range (⌊Y k⌋₊+1) := sdiff_subset.trans (filter_subset _ _)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add ((Nat.floor_le (rpow_nonneg (by linarith : 0 ≤ k) _)).trans hY) le_rfl
  have hs : (∑ p ∈ supportSet P k, |ShortGaussian.coeff D k p|) ≤ ((supportSet P k).card:ℝ) := by
    have ht (p : ℕ) (h : p ∈ supportSet P k) : |ShortGaussian.coeff D k p| ≤ 1 := by
      rw [ShortGaussian.coeff,abs_div,abs_of_nonneg (sqrt_nonneg _)]
      exact (div_le_self (abs_nonneg _) (one_le_sqrt.mpr hb)).trans (FirstMoment.character _ _)
    simpa using sum_le_card_nsmul _ _ _ ht
  nlinarith
open QuadraticTwists.Exceptions
variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (first (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (first (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (first (R k)))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (first (R k))))^A)

include E sw hA hk hi hj hq
theorem rows :
    WickRows (Joint.left R) P (fun k => trim (R k) P)
      (fun k => ShortGaussian.coeff (R k).D₁ (K (first (R k))))
      (fun k => ShortGaussian.coeff (R k).D₂ (K (first (R k)))) := by
  let w := fun n => K (first (R n))
  have hw : Tendsto w atTop atTop := hk
  have hbound : ∀ᶠ n in atTop, (((R n).D₁.q * (R n).D₂.q : ℕ):ℝ) ≤ w n := by
    filter_upwards [hw.eventually (eventually_gt_atTop 1),
      (hi.add hj).eventually_lt_const (by norm_num : (0:ℝ)+0 < 1)] with n hn hh
    have ha := Nat.cast_pos (α := ℝ) |>.mpr (R n).D₁.positive
    have hb := Nat.cast_pos (α := ℝ) |>.mpr (R n).D₂.positive
    rw [Nat.cast_mul,← log_le_log_iff (mul_pos ha hb) (zero_lt_one.trans hn),
      Real.log_mul ha.ne' hb.ne']
    rw [← add_div] at hh
    exact ((div_lt_iff₀ (Real.log_pos hn)).mp hh).le.trans_eq (one_mul _)
  have hd := deleted_limit E hw (fun n => Nat.mul_pos (R n).D₁.positive (R n).D₂.positive) hbound
  have hcov (D G : ℕ → Twist) {c : ℝ}
      (hv : Tendsto (fun n => cov (supportSet P (w n)) (ShortGaussian.coeff (D n) (w n))
        (ShortGaussian.coeff (G n) (w n))) atTop (𝓝 c)) :
      Tendsto (fun n => cov (trim (R n) P) (ShortGaussian.coeff (D n) (w n)) (ShortGaussian.coeff (G n) (w n)))
        atTop (𝓝 c) := by
    apply hv.congr_dist
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hd
    filter_upwards [(B_top.comp hw).eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.dist_eq]
    first | exact remove _ _ _ _ hn | rw [abs_sub_comm]; exact remove _ _ _ _ hn
  have hcost (D : ℕ → Twist) : ∀ᶠ n in atTop,
      2 * (∑ p ∈ trim (R n) P, |ShortGaussian.coeff (D n) (w n) p|) ≤ w n^2 := by
    filter_upwards [hw.eventually (cost_all P)] with n hn
    apply le_trans _ (hn (D n))
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => abs_nonneg _)) (by norm_num)
  have hprime (k p : ℕ) (h : p ∈ trim (R k) P) : Nat.Prime p :=
    (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).2
  refine ⟨⟨hprime,?_⟩,hcost _,hcost _,?_,?_,
    hcov _ _ (moving_self E (fun k => (R k).D₁) P hp hw hi),
    hcov _ _ (moving_self E (fun k => (R k).D₂) P hp hw hj),
    hcov _ _ (moving_cross R P hp E sw hA hk hi hj hq)⟩
  · refine ⟨fun k => scale (w k),fun k => 1 / B (w k),2,
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop (B_top.comp hw),?_⟩
    filter_upwards [hw.eventually (B_top.eventually (eventually_gt_atTop 0)),
      hw.eventually ((reciprocal_limit E P hp).eventually_lt_const (by norm_num : (1:ℝ)<2))]
      with k hb hv
    refine ⟨by positivity,?_,fun p h => ⟨scale_bound _ _ _,scale_bound _ _ _,?_⟩⟩
    · rw [PrimeMoment.variance]
      simp only [scale_sq hb.le,← sum_div]
      apply le_trans _ hv.le
      exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)) hb.le
    · rw [scale_sq hb.le]
      exact div_le_div_of_nonneg_right (div_le_self zero_le_one
        (by exact_mod_cast (hprime k p h).pos : (1:ℝ) ≤ p)) hb.le
  · intro j
    obtain ⟨b,hb,hl,ht⟩ := length j
    refine ⟨b,hb,hl,?_⟩
    filter_upwards [hw.eventually ht] with k hk
    exact fun p h => (PrimeSum.prime_bounds (mem_sdiff.mp (mem_sdiff.mp h).1).1).2.trans hk
  · intro s hs
    exact Eventually.of_forall fun k p h => ((hprime k p h).coprime_iff_not_dvd.mpr
      fun hd => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (hs.2 p (hprime k p h) hd)).symm

end QuadraticTwists.Arithmetic.Joint.VaryRows
