import QuadraticTwists.Conductor
import QuadraticTwists.Growth
import QuadraticTwists.TraceError
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv

/-! # The logarithmic main term of the square diagonal

Convexity controls the logarithmic derivative of the Gamma factor.
A fixed prime cutoff and the elementary radical bound treat the
primes dividing the conductor. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Filter Topology Finset TraceError

theorem gamma_slope {x : ℝ} (hx : 0 < x) :
    slope (Real.log ∘ Real.Gamma) x (x+1) = Real.log x := by
  rw [slope_def_field]
  simp [Real.Gamma_add_one hx.ne',Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

theorem digamma_bounds {x : ℝ} (hx : 1 < x) :
    log (x-1) ≤ deriv Real.Gamma x / Real.Gamma x ∧
    deriv Real.Gamma x / Real.Gamma x ≤ log x := by
  have hp := zero_lt_one.trans hx
  have hγ := Real.differentiableAt_Gamma (s := x) fun m =>
    ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt hp)
  have h : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
    hγ.hasDerivAt.log (Real.Gamma_pos_of_pos hp).ne'
  rw [← h.deriv]
  constructor
  · have hs := gamma_slope (sub_pos.mpr hx)
    rw [sub_add_cancel] at hs
    rw [← hs]
    exact Real.convexOn_log_Gamma.slope_le_deriv (sub_pos.mpr hx) hp (by linarith) h.differentiableAt
  · rw [← gamma_slope hp]
    exact Real.convexOn_log_Gamma.deriv_le_slope hp (show 0 < x+1 by positivity)
      (by linarith) h.differentiableAt

theorem digamma_weight {x : ℝ} (hx : 4 ≤ x) :
    |deriv Real.Gamma (x/2) / Real.Gamma (x/2) - log x| ≤ log 4 := by
  obtain ⟨hl,hu⟩ := digamma_bounds (show 1 < x/2 by linarith)
  have hp : 0 < x := by linarith
  have hm := log_le_log (by positivity : 0 < x/4) (show x/4 ≤ x/2-1 by linarith)
  rw [log_div hp.ne' (by norm_num)] at hm
  have ht := log_le_log (by positivity : 0 < x/2) (show x/2 ≤ x by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 4)]⟩

theorem multiples_bound {p n : ℕ} (hp : p.Prime) (h : p ≤ n) :
    n ≤ 2 * ((Icc 1 n).filter (fun i => p ∣ i)).card * p := by
  have hc : n/p ≤ ((Icc 1 n).filter (fun i => p ∣ i)).card := by
    have hi : Set.InjOn (fun i => p*i) ↑(Icc 1 (n/p)) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    have hm : (Icc 1 (n/p)).image (fun i => p*i) ⊆ (Icc 1 n).filter (fun i => p ∣ i) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hg,hh⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hg,
        (Nat.mul_le_mul_left _ hh).trans (Nat.mul_div_le n p)⟩,dvd_mul_right p i⟩
    have := card_le_card hm
    rwa [card_image_of_injOn hi,Nat.card_Icc,Nat.add_sub_cancel] at this
  have hp' : 0 < n/p := Nat.div_pos h hp.pos
  have he : n < (n/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
  exact he.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem weighted_primes {P : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ n) :
    ∑ p ∈ P, log p / ((p:ℝ)-1) ≤ 4 * log n := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ 4 * ∑ p ∈ P, ∑ m ∈ Icc 1 n, if p ∣ m then log p else 0 := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply sum_le_sum
      intro p h
      obtain ⟨hp',hle⟩ := hp p h
      have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp'.two_le
      have hc : (n:ℝ) ≤ 2 * (((Icc 1 n).filter (fun m => p ∣ m)).card : ℝ) * p := by
        exact_mod_cast multiples_bound hp' hle
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc,
        div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
      refine (mul_le_mul_of_nonneg_right hc (log_natCast_nonneg p)).trans ?_
      nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith)
        (mul_nonneg (Nat.cast_nonneg (((Icc 1 n).filter (fun m => p ∣ m)).card) (α := ℝ))
          (log_natCast_nonneg p))]
    _ ≤ 4 * ∑ _m ∈ Icc 1 n, log n := by
      rw [sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro m hm
      obtain ⟨hm,hm'⟩ := mem_Icc.mp hm
      rw [← sum_filter]
      refine le_trans ?_ ((prime_log hm).trans (log_le_log (by exact_mod_cast hm : 0 < (m:ℝ))
        (Nat.cast_le.mpr hm')))
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => log_natCast_nonneg p)
      intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(hp p h).1,h',Nat.ne_of_gt hm⟩
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]; ring

theorem removed_primes {q : ℕ} (hq : 0 < q) :
    |∑ p ∈ q.primeFactors, log p / ((p:ℝ)-1)| ≤ 4 * log (1+log q) + 1 := by
  have hpos (p : ℕ) (hp : p ∈ q.primeFactors) : 2 ≤ (p:ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have hnneg : 0 ≤ ∑ p ∈ q.primeFactors, log p / ((p:ℝ)-1) :=
    sum_nonneg fun p hp => div_nonneg (log_natCast_nonneg _) (by linarith [hpos p hp])
  let n := ⌊log q⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlo : log q < n := by simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (log q)
  have hhi : (n:ℝ) ≤ 1 + log q := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (log_natCast_nonneg q)]
  rw [abs_of_nonneg hnneg,← sum_filter_add_sum_filter_not _ (fun p => p ≤ n)]
  apply add_le_add
  · refine (weighted_primes hn ?_).trans (mul_le_mul_of_nonneg_left
      (log_le_log hn' hhi) (by norm_num))
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primeFactors.mp h).1,h'⟩
  · calc
      _ ≤ ∑ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ n), log p / n := by
        apply sum_le_sum
        intro p h
        have ht : n+1 ≤ p := Nat.lt_of_not_ge (mem_filter.mp h).2
        have ht' : (n:ℝ)+1 ≤ p := by exact_mod_cast ht
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) hn' (by linarith)
      _ ≤ ∑ p ∈ q.primeFactors, log p / n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p _ _ => div_nonneg (log_natCast_nonneg p) hn'.le)
      _ ≤ 1 := by
        rw [← sum_div,div_le_one hn']
        exact (prime_log hq).trans hlo.le

def constantError := log 4 + |euler - log (2*π)| + 1

theorem constantError_pos : 0 < constantError := by
  unfold constantError
  have := log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  positivity

/-- Explicit bound before passing to a sequence, valid for q = 1 as well. -/
theorem constant_bound (J : Instance) (hk : 4 ≤ K J) :
    |Cq J - log (K J * (J.D.q:ℝ))| ≤ constantError + 4 * log (1 + log J.D.q) := by
  have hp : (0:ℝ) < J.D.q := by exact_mod_cast J.D.positive
  have hK : 0 < K J := by linarith
  rw [Cq,log_div hp.ne' (by positivity),log_mul hK.ne' hp.ne']
  let a := deriv Real.Gamma (K J/2) / Real.Gamma (K J/2)
  let b := ∑ p ∈ J.D.q.primeFactors, log p / ((p:ℝ)-1)
  have he : a + (log J.D.q - log (2*π)) + euler + b - (log (K J)+log J.D.q) =
      (a-log (K J)) + (euler - log (2*π)) + b := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  apply (add_le_add (abs_add_le _ _) (removed_primes J.D.positive)).trans
  unfold constantError
  linarith [show |a - log (K J)| ≤ log 4 from digamma_weight hk]

theorem constant_limit (J : ℕ → Instance) {δ M : ℝ} (hd : 0 ≤ δ) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Tendsto (fun k => (Cq (J k) - log (K (J k) * ((J k).D.q:ℝ))) / log (K (J k)))
      atTop (𝓝 0) := by
  obtain ⟨T,hT,hb⟩ := budget_growth J ∅ hd hm hw hq
  let u := fun k => 1 + log (J k).D.q
  have hu (k : ℕ) : 1 ≤ u k := le_add_of_nonneg_right (log_natCast_nonneg _)
  have hx : Tendsto (fun k => log (K (J k))) atTop atTop :=
    Real.tendsto_log_atTop.comp hw
  have ht := (Growth.moving_log (u := u) hT hx
    (hb.mono fun k hk => ⟨hu k,by simpa [budget,localLog,u] using hk⟩)).const_mul (constantError + 4)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hw.eventually (eventually_ge_atTop 4)] with k hk
  have hl := log_nonneg (hu k)
  have h₁ : 1 ≤ (1+log (u k))^3 := one_le_pow₀ (by linarith)
  have h₂ : log (u k) ≤ (1+log (u k))^3 := by
    have ht' : 1+log (u k) ≤ (1+log (u k))^3 := le_self_pow₀ (by linarith) (by decide)
    linarith
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (log_pos (weight_gt _)),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (log_pos (weight_gt _)).le
  refine (constant_bound (J k) hk).trans ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right constantError_pos.le h₁)
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

end QuadraticTwists.Arithmetic.Sieve
