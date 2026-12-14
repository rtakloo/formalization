import QuadraticTwists.MovingUpper

/-! # A second row for one varying twist, without a second character -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError PrimeMoment Finset Filter Topology Real Gaussian Typical ShortGaussian

/-- At each step choose the sign opposite to the partial covariance. -/
theorem balance (S : Finset ℕ) (x : ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hx : ∀ p ∈ S, x p ^ 2 ≤ d) :
    ∃ y : ℕ → ℝ, (∀ p, |y p| = |x p|) ∧ |cov S x y| ≤ d := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,fun _ => rfl,by simpa [cov] using hd⟩
  | @insert p S hp ih =>
    obtain ⟨y,hy,h⟩ := ih (fun q h => hx q (mem_insert_of_mem h))
    let v := if 0 ≤ cov S x y then -x p else x p
    let z := Function.update y p v
    refine ⟨z,?_,?_⟩
    · intro q
      by_cases hq : q = p
      · subst q; simp [z,v]; split <;> simp
      · simp [z,hq,hy]
    have he : cov (insert p S) x z = x p * v + cov S x y := by
      rw [cov,sum_insert hp,show z p = v by simp [z]]
      exact congrArg (_ + ·) (sum_congr rfl fun q hq => by
        simp [z,show q ≠ p from fun h => hp (h ▸ hq)])
    have hl := hx p (mem_insert_self p S)
    rw [he,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    unfold v
    split <;> constructor <;> nlinarith

def shortSet (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ) (k : ℕ) :=
  small (box (J k) P a) (Y (K (J k)))

def movingRow (J : ℕ → Instance) (k : ℕ) := ShortGaussian.coeff (J k).D (K (J k))

variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}

theorem moving_sq (k : ℕ) (hb : 0 ≤ B (K (J k))) (p : ℕ) (h : p ∈ shortSet J P a k) :
    movingRow J k p ^ 2 = 1/(p:ℝ) / B (K (J k)) := by
  rw [movingRow,ShortGaussian.coeff,div_pow,sq_sqrt hb]
  exact congrArg (fun z => z / B (K (J k))) (support_alpha (box (J k) P a) (mem_filter.mp h).1)

variable (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
include E hp hd hm ha ha' hw hq

theorem moving_variance :
    Tendsto (fun k => cov (shortSet J P a k) (movingRow J k) (movingRow J k))
      atTop (𝓝 1) := by
  obtain ⟨C,_,hc⟩ := moving_cost J P E hp hd hm hw hq ha ha'
  have ht := B_top.comp hw
  have hr : Tendsto (fun k => root (K (J k)) / B (K (J k))) atTop (𝓝 0) := by
    have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).comp ht
    refine hl.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
    change B (K (J k)) ^ (-(3/4):ℝ) = _
    change 0 < B (K (J k)) at hk
    rw [show (-(3/4):ℝ) = 1/4-1 by norm_num, rpow_sub hk, rpow_one]; rfl
  have hu := (tendsto_const_nhds (x := C)).div_atTop ht
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_mul 2)).sub hu
  have hh := (tendsto_const_nhds (x := (1:ℝ))).add hu
  simp only [mul_zero,sub_zero,add_zero] at hl hh
  have he : ∀ᶠ k in atTop, 1 - 2*(root (K (J k))/B (K (J k))) - C/B (K (J k)) ≤
      cov (shortSet J P a k) (movingRow J k) (movingRow J k) ∧
      cov (shortSet J P a k) (movingRow J k) (movingRow J k) ≤ 1 + C/B (K (J k)) := by
    filter_upwards [hc,ht.eventually (eventually_gt_atTop 0)] with k hk hb
    change 0 < B (K (J k)) at hb
    have eq : cov (shortSet J P a k) (movingRow J k) (movingRow J k) =
        (∑ p ∈ shortSet J P a k, 1/(p:ℝ)) / B (K (J k)) := by
      rw [cov,sum_div]
      exact sum_congr rfl fun p h => by rw [← sq,moving_sq J P k hb.le p h]
    rw [eq]
    have h₁ := div_le_div_of_nonneg_right hk.1 hb.le
    have h₂ := div_le_div_of_nonneg_right hk.2 hb.le
    rw [sub_div,sub_div,div_self hb.ne',mul_div_assoc] at h₁
    rw [add_div,div_self hb.ne'] at h₂
    exact ⟨h₁,h₂⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)

theorem balanced_rows :
    ∃ y, (∀ k p, |y k p| = |movingRow J k p|) ∧ WickRows J P (shortSet J P a) (movingRow J) y := by
  let T := shortSet J P a
  let x := movingRow J
  let d := fun k => 1 / B (K (J k))
  have hprime (k p) (h : p ∈ T k) := (Compare.small_mem h).1
  have hs (k) : ∃ z : ℕ → ℝ, (∀ p, |z p| = |x k p|) ∧
      (0 < B (K (J k)) → |cov (T k) (x k) z| ≤ d k) := by
    by_cases hb : 0 < B (K (J k))
    · have hx (p) (h : p ∈ T k) : x k p ^ 2 ≤ d k := by
        rw [show x k p ^ 2 = _ from moving_sq J P k hb.le p h]
        exact div_le_div_of_nonneg_right (div_le_self zero_le_one
          (by exact_mod_cast (hprime k p h).pos : (1:ℝ) ≤ p)) hb.le
      obtain ⟨z,hz,h⟩ := balance (T k) (x k) (show 0 ≤ d k by unfold d; positivity) hx
      exact ⟨z,hz,fun _ => h⟩
    exact ⟨x k,fun _ => rfl,fun h => (hb h).elim⟩
  choose y hy hy' using hs
  have hb := (B_top.comp hw).eventually (eventually_gt_atTop 0)
  have ht : Tendsto d atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop (B_top.comp hw)
  have hv := moving_variance J P E hp hd hm ha ha' hw hq
  have hc : ∀ᶠ k in atTop, 2 * (∑ p ∈ T k, |x k p|) ≤ K (J k)^2 := by
    filter_upwards [(B_top.comp hw).eventually (eventually_ge_atTop 1),
      hw.eventually (eventually_ge_atTop 4),hw.eventually (rate_zero.eventually_lt_const zero_lt_one)]
      with k hB hk hr
    have hY : Y (K (J k)) ≤ K (J k) := rpow_le_self_of_one_le (weight_gt _).le hr.le
    have hcard : ((T k).card:ℝ) ≤ Y (K (J k)) := Compare.count (box (J k) P a)
      (one_le_rpow (weight_gt _).le (exp_pos _).le)
    have hsum : (∑ p ∈ T k, |x k p|) ≤ ((T k).card:ℝ) := by
      have he (p : ℕ) (_ : p ∈ T k) : |x k p| ≤ 1 := by
        rw [show x k p = alpha (J k).D p / √(B (K (J k))) from rfl,
          abs_div,abs_of_nonneg (sqrt_nonneg _)]
        exact (div_le_self (abs_nonneg _) (one_le_sqrt.mpr hB)).trans (FirstMoment.character _ _)
      simpa using sum_le_card_nsmul _ _ _ he
    nlinarith
  refine ⟨y,hy,⟨⟨hprime,?_⟩,hc,?_,?_,?_,hv,?_,?_⟩⟩
  · refine ⟨fun k => scale (K (J k)),d,2,ht,?_⟩
    filter_upwards [hb,hv.eventually_lt_const (by norm_num : (1:ℝ)<2)] with k hk h
    change 0 < B (K (J k)) at hk
    refine ⟨by unfold d; positivity,?_,fun p hp => ⟨scale_bound _ _ _,?_,?_⟩⟩
    · refine le_trans (le_of_eq ?_) h.le
      unfold PrimeMoment.variance cov
      exact sum_congr rfl fun p hp => by
        rw [scale_sq hk.le,← sq,moving_sq J P k hk.le p hp]
    · rw [hy]
      exact scale_bound _ _ _
    · rw [scale_sq hk.le]
      exact div_le_div_of_nonneg_right (div_le_self zero_le_one
        (by exact_mod_cast (hprime k p hp).pos : (1:ℝ) ≤ p)) hk.le
  · simpa only [hy] using hc
  · intro j
    obtain ⟨b,hm',hl,ht'⟩ := ShortGaussian.length j
    refine ⟨b,hm',hl,?_⟩
    filter_upwards [hw.eventually ht'] with k hk
    exact fun p h => (Compare.small_mem h).2.trans hk
  · intro s hs
    refine Eventually.of_forall fun k p h => ((hprime k p h).coprime_iff_not_dvd.mpr ?_).symm
    exact fun hd => (mem_sdiff.mp (mem_filter.mp h).1).2
      (mem_union_left _ (hs.2 p (hprime k p h) hd))
  · refine hv.congr fun k => sum_congr rfl fun p _ => ?_
    rw [← sq,← sq,← sq_abs (y k p),hy,sq_abs]
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hb.mono fun k hk => hy' k hk) ht

theorem moving_rows :
    ∃ y, WickRows J P (shortSet J P a) (movingRow J) y := by
  obtain ⟨y,_,hy⟩ := balanced_rows J P E hp hd hm ha ha' hw hq
  exact ⟨y,hy⟩

end QuadraticTwists.Arithmetic.Joint.LogTilt
