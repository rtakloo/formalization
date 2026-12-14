import QuadraticTwists.WickWalk
import QuadraticTwists.TiltLength

/-! # The F = 1 case of the prime-sum moments of Lemma 16.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.ShortGaussian
open Sieve Transfer TraceError PrimeMoment Finset Filter Topology Real Gaussian

/-- Partial summation with a bounded logarithmic prefix. -/
theorem strip_log (f : ℕ → ℝ) {C : ℝ} (_hc : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → |∑ p ∈ primes n, f p * log p| ≤ C)
    (y : ℝ) (hy : 2 ≤ y) : |∑ p ∈ primes y, f p| ≤ C / log 2 := by
  let U (n : ℕ) := ∑ p ∈ primes n, f p
  let V (n : ℕ) := ∑ p ∈ primes n, f p * log p
  have hx (n : ℕ) (hn : 2 ≤ n) :
      |U n - V n / log n| ≤ C / log 2 - C / log n := by
    induction n,hn using Nat.le_induction with
    | base =>
      have he : primes 2 = {2} := by norm_num [primes,range_succ,filter_insert]; decide
      simp [U,V,he,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
    | succ n hn ih =>
      let m := n+1
      have hl : 1 < (n:ℝ) := by exact_mod_cast hn
      have hnm : (n:ℝ) ≤ m := by exact_mod_cast Nat.le_succ n
      have hp := log_pos hl
      have hq := log_pos (hl.trans_le hnm)
      have hh : U m - V m / log m = U n - V n / log m := by
        simp only [U,V,primes,m,Nat.floor_natCast]
        rw [@range_succ (n+1),filter_insert]
        split
        · rw [sum_insert (by simp),sum_insert (by simp),add_div,
            mul_div_cancel_right₀ _ hq.ne']
          ring
        · rfl
      have he : 0 ≤ 1 / log n - 1 / log m :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hp (log_le_log (by positivity) hnm))
      rw [hh,show U n - V n / log m = U n - V n / log n +
        V n * (1/log n - 1/log m) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg he]
      exact (add_le_add ih (mul_le_mul_of_nonneg_right (h n (by omega)) he)).trans_eq (by ring)
  let n := ⌊y⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by simpa using hy)
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have he : primes y = primes (n:ℝ) := by simp [primes,n]
  rw [he]
  change |U n| ≤ _
  rw [← sub_add_cancel (U n) (V n / log n)]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos hp]
  exact (add_le_add (hx n hn) (div_le_div_of_nonneg_right (h n (by omega)) hp.le)).trans_eq
    (sub_add_cancel _ _)

theorem signed_bound (R : Pair) (d : MixedInput.AdditiveDavenport) :
    ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y → |∑ p ∈ primes y, wt R.D₁ R.D₂ p| ≤ C := by
  obtain ⟨M,hm⟩ := MixedCharacter.mangoldt_bound R d
  obtain ⟨N,hn⟩ := MixedCharacter.remove_powers R
  refine ⟨(|M|+|N|)/log 2,strip_log _ (by positivity) ?_⟩
  intro n h
  have hl : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have ht := add_le_add ((hm n hl).trans (le_abs_self M)) ((hn n hl).trans (le_abs_self N))
  exact (abs_sub _ _ |>.trans ht) |>.trans' (by rw [sub_sub_cancel])

def B (k : ℝ) := log (log k)
def rate (k : ℝ) := exp (-(B k ^ (1/4:ℝ)))
def Y (k : ℝ) := k ^ rate k

theorem B_top : Tendsto B atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

theorem rate_zero : Tendsto rate atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp B_top))

theorem ratio_limit : Tendsto (fun k => log (log (Y k)) / B k) atTop (𝓝 1) := by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ)<3/4 by norm_num)).comp B_top
  have ht := h.const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),B_top.eventually (eventually_gt_atTop 0)] with k hk hb
  change 1 - B k ^ (-(3/4:ℝ)) = _
  rw [Y,log_rpow (zero_lt_one.trans hk),log_mul (show rate k ≠ 0 from (exp_pos _).ne') (log_pos hk).ne',
    rate,log_exp,add_div,show log (log k) = B k by rfl,div_self hb.ne',neg_div,
    show -(3/4:ℝ) = 1/4-1 by norm_num,rpow_sub hb,rpow_one]
  ring

theorem Y_top : Tendsto Y atTop atTop := by
  have ht := ratio_limit.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  have h : Tendsto (fun k => log (log (Y k))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (B_top.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    filter_upwards [ht,B_top.eventually (eventually_gt_atTop 0)] with k hk hp
    exact ((lt_div_iff₀ hp).mp hk).le
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_gt_atTop (1:ℝ)] with k hk
  have hu : 1 < Y k := one_lt_rpow hk (exp_pos _)
  linarith [log_le_sub_one_of_pos (log_pos hu),log_le_sub_one_of_pos (zero_lt_one.trans hu)]


def supportSet (P : Finset ℕ) (k : ℝ) := primes (Y k) \ P
def coeff (D : Twist) (k : ℝ) (p : ℕ) := alpha D p / √(B k)

theorem reciprocal_limit (E : PrimeEstimates) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (fun k => (∑ p ∈ supportSet P k, 1/(p:ℝ)) / B k) atTop (𝓝 1) := by
  obtain ⟨C,_,hc⟩ := Typical.reciprocals E
  let U := ∑ p ∈ P, 1/(p:ℝ)
  have h : Tendsto (fun k => ((∑ p ∈ primes (Y k), 1/(p:ℝ)) - log (log (Y k))) / B k)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := C)).div_atTop B_top)
    filter_upwards [Y_top.eventually (eventually_ge_atTop 2),
      B_top.eventually (eventually_gt_atTop 0)] with k hk hb
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hb]
    exact div_le_div_of_nonneg_right (hc _ hk) hb.le
  have ht := (h.add ratio_limit).sub ((tendsto_const_nhds (x := U)).div_atTop B_top)
  rw [zero_add,sub_zero] at ht
  apply ht.congr'
  have hs : ∀ᶠ k in atTop, ∀ p ∈ P, (p:ℝ) ≤ Y k :=
    (eventually_all_finset P).mpr fun p _ => Y_top.eventually (eventually_ge_atTop _)
  filter_upwards [hs] with k hk
  have hsub : P ⊆ primes (Y k) := fun p h => mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor (hk p h))),hp p h⟩
  rw [supportSet,sum_sdiff_eq_sub hsub,← add_div,sub_add_cancel,sub_div]

theorem cov_eq (D E : Twist) (k : ℝ) (hk : 0 < B k) (P : Finset ℕ) :
    cov (supportSet P k) (coeff D k) (coeff E k) =
      (∑ p ∈ supportSet P k, wt D E p) / B k := by
  rw [cov,sum_div]
  exact sum_congr rfl fun p _ => by rw [coeff,coeff,div_mul_div_comm,mul_self_sqrt hk.le,wt]

theorem self_limit (E : PrimeEstimates) (D : Twist) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : D.q.primeFactors ⊆ P) :
    Tendsto (fun k => cov (supportSet P k) (coeff D k) (coeff D k)) atTop (𝓝 1) := by
  apply (reciprocal_limit E P hp).congr'
  filter_upwards [B_top.eventually (eventually_gt_atTop 0)] with k hk
  rw [cov_eq D D k hk]
  congr 1
  refine sum_congr rfl fun p h => ?_
  have hp' := (mem_filter.mp (mem_sdiff.mp h).1).2
  have hh : p.Coprime D.q := hp'.coprime_iff_not_dvd.mpr fun hv =>
    (mem_sdiff.mp h).2 (hd (Nat.mem_primeFactors.mpr ⟨hp',hv,D.positive.ne'⟩))
  rw [wt,← sq,SecondStart.square_character,if_pos ((ZMod.isUnit_iff_coprime _ _).mpr hh)]

theorem cross_limit (R : Pair) (d : MixedInput.AdditiveDavenport) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (fun k => cov (supportSet P k) (coeff R.D₁ k) (coeff R.D₂ k)) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := signed_bound R d
  let U := ∑ p ∈ P, wt R.D₁ R.D₂ p
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := C+|U|)).div_atTop B_top)
  have hs : ∀ᶠ k in atTop, ∀ p ∈ P, (p:ℝ) ≤ Y k :=
    (eventually_all_finset P).mpr fun p _ => Y_top.eventually (eventually_ge_atTop _)
  filter_upwards [hs,B_top.eventually (eventually_gt_atTop 0),
    Y_top.eventually (eventually_ge_atTop 2)] with k hk hb hy
  have hsub : P ⊆ primes (Y k) := fun p h => mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor (hk p h))),hp p h⟩
  rw [cov_eq _ _ k hb,supportSet,sum_sdiff_eq_sub hsub,Real.norm_eq_abs,abs_div,abs_of_pos hb]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hc _ hy) le_rfl)) hb.le


def scale (k : ℝ) (p : ℕ) := 1 / √(p:ℝ) / √(B k)

theorem scale_sq {k : ℝ} (hb : 0 ≤ B k) (p : ℕ) :
    scale k p ^ 2 = (1/(p:ℝ)) / B k := by
  rw [scale,div_pow,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt hb]

theorem scale_bound (D : Twist) (k : ℝ) (p : ℕ) : |coeff D k p| ≤ scale k p := by
  rw [coeff,alpha,abs_div,abs_div,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (D.χ.norm_le_one _)) (sqrt_nonneg _)) (sqrt_nonneg _)

theorem length (d : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b*d < 2 ∧ ∀ᶠ k in atTop, Y k ≤ k^b := by
  let b : ℝ := 1/(d+1:ℝ)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_,?_⟩
  · unfold b
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  · filter_upwards [rate_zero.eventually_lt_const hb,eventually_ge_atTop (1:ℝ)] with k hk hk'
    exact rpow_le_rpow_of_exponent_le hk' hk.le

theorem cost (D : Twist) (P : Finset ℕ) :
    ∀ᶠ k in atTop, 2 * (∑ p ∈ supportSet P k, |coeff D k p|) ≤ k^2 := by
  filter_upwards [B_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop (4:ℝ),
    rate_zero.eventually_lt_const zero_lt_one] with k hb hk hr
  have hY : Y k ≤ k := rpow_le_self_of_one_le (by linarith) hr.le
  have hcard : ((supportSet P k).card:ℝ) ≤ k+1 := by
    have hsub : supportSet P k ⊆ range (⌊Y k⌋₊+1) := sdiff_subset.trans (filter_subset _ _)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add ((Nat.floor_le (rpow_nonneg (by linarith : 0 ≤ k) _)).trans hY) le_rfl
  have hs : (∑ p ∈ supportSet P k, |coeff D k p|) ≤ ((supportSet P k).card:ℝ) := by
    have ht (p : ℕ) (h : p ∈ supportSet P k) : |coeff D k p| ≤ 1 := by
      rw [coeff,abs_div,abs_of_nonneg (sqrt_nonneg _)]
      exact (div_le_self (abs_nonneg _) (one_le_sqrt.mpr hb)).trans (FirstMoment.character _ _)
    simpa using sum_le_card_nsmul _ _ _ ht
  nlinarith

variable (J : ℕ → Instance) (R : Pair) (P : Finset ℕ)

def sets (k : ℕ) := supportSet P (K (J k))
def row (D : Twist) (k : ℕ) := coeff D (K (J k))

theorem rows (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hp : ∀ p ∈ P, Nat.Prime p) (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P) :
    WickRows J P (sets J P) (row J R.D₁) (row J R.D₂) := by
  have hprime (k p : ℕ) (h : p ∈ sets J P k) : Nat.Prime p :=
    (mem_filter.mp (mem_sdiff.mp h).1).2
  refine ⟨⟨hprime,?_⟩,hw.eventually (cost _ _),hw.eventually (cost _ _),?_,?_,
    (self_limit E _ _ hp h₁).comp hw,(self_limit E _ _ hp h₂).comp hw,
    (cross_limit R d P hp).comp hw⟩
  · refine ⟨fun k => scale (K (J k)),fun k => 1 / B (K (J k)),2,
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop (B_top.comp hw),?_⟩
    filter_upwards [hw.eventually (B_top.eventually (eventually_gt_atTop 0)),
      hw.eventually ((reciprocal_limit E P hp).eventually_lt_const (by norm_num : (1:ℝ)<2))]
      with k hb hv
    refine ⟨by positivity,?_,fun p h => ⟨scale_bound _ _ _,scale_bound _ _ _,?_⟩⟩
    · rw [PrimeMoment.variance]
      simp only [scale_sq hb.le,← sum_div]
      exact hv.le
    · rw [scale_sq hb.le]
      exact div_le_div_of_nonneg_right (div_le_self zero_le_one
        (by exact_mod_cast (hprime k p h).pos : (1:ℝ) ≤ p)) hb.le
  · intro j
    obtain ⟨b,hb,hl,ht⟩ := length j
    refine ⟨b,hb,hl,?_⟩
    filter_upwards [hw.eventually ht] with k hk
    exact fun p h => (PrimeSum.prime_bounds (mem_sdiff.mp h).1).2.trans hk
  · intro s hs
    exact Eventually.of_forall fun k p h => ((hprime k p h).coprime_iff_not_dvd.mpr
      fun hd => (mem_sdiff.mp h).2 (hs.2 p (hprime k p h) hd)).symm


def Z (D : Twist) (k : ℕ) (i : Fin (J k).F.d) :=
  poly (sets J P k) (row J D k) (J k).F i

theorem Z_formula (D : Twist) (k : ℕ) (i : Fin (J k).F.d) :
    Z J P D k i = (∑ p ∈ primes (Y (K (J k))) \ P, alpha D p * eigen (J k).F i p) /
      √(B (K (J k))) := by
  rw [Z,poly,sum_div]
  exact sum_congr rfl fun p _ => by rw [row,coeff,div_mul_eq_mul_div]

open MeasureTheory
variable (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hp : ∀ p ∈ P, Nat.Prime p) (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)
include E d H hh hw hp h₁ h₂ hω D hg

theorem moments (i j : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j))) atTop
        (𝓝 ((wick i * wick j) * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) :=
  continuous_wick H hh hw (rows J R P E d hw hp h₁ h₂) hω D hp i j G hg

/-- A real polynomial presented as a finite coefficient table. -/
theorem polynomial (U : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ∑ r ∈ U, c r * (Z J P R.D₁ k t ^ r.1 * Z J P R.D₂ k t ^ r.2))) atTop
        (𝓝 ((∑ r ∈ U, c r * (wick r.1 * wick r.2)) *
          (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have ht := tendsto_finset_sum U (fun r _ =>
    (moments J R P E d H hh hw hp h₁ h₂ hω D G hg r.1 r.2).const_mul (c r))
  rw [sum_mul]
  simp only [mul_assoc] at ht ⊢
  apply ht.congr
  intro k
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Use a density against the uniform law to retain the original
unnormalized harmonic weights, even if the limiting test mass is zero. -/
theorem rectangles (M : MethodOfMoments) (hG : ∀ v, 0 ≤ G v)
    (I : Gaussian.Box) (ξ : ℝ) (hi : Valid I ξ) :
    Tendsto (fun k => ∑ t ∈ region (Z J P R.D₁) (Z J P R.D₂) I ξ k,
      weight (J k).F t * G (coords P hp D (J k).F t)) atTop
      (𝓝 ((∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * limitMass I ξ)) := by
  let f := fun k (t : Fin (J k).F.d) =>
    ((J k).F.d:ℝ) * (weight (J k).F t * G (coords P hp D (J k).F t))
  let μ := fun k => uniform (J k).F
  have he (k : ℕ) (t : Fin (J k).F.d) :
      (μ k).w t * f k t = weight (J k).F t * G (coords P hp D (J k).F t) := by
    have hn : (0:ℝ) < (J k).F.d := by exact_mod_cast (J k).F.positive
    unfold μ f
    simp only [uniform]
    rw [← mul_assoc,div_mul_cancel₀ _ hn.ne',one_mul]
  have hm : Mixed μ (Z J P R.D₁) (Z J P R.D₂) f
      (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) := by
    intro i j
    have ht := moments J R P E d H hh hw hp h₁ h₂ hω D G hg i j
    rw [mul_comm (wick i * wick j)] at ht
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,← mul_assoc,he]
  have hf : ∀ k t, 0 ≤ f k t :=
    fun k t => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hω k t).le (hG _))
  simpa only [restricted,he] using hm.positive M hf I ξ hi

end QuadraticTwists.Arithmetic.Joint.ShortGaussian

