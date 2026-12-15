import QuadraticTwists.Dyadic
/-! # Logarithmically weighted discarded boxes of §21 -/
noncomputable section
namespace QuadraticTwists.DiffTrace.DyadicLog
open Real DoublePoisson.Dyadic

def geo (δ : ℝ) (m : ℤ) := exp (-δ * |(m:ℝ)| * log 2)

theorem geometric {δ : ℝ} (hd : 0 < δ) : Summable (geo δ) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := summable_geometric_of_lt_one (exp_pos (-δ * log 2)).le
    (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> apply h.congr <;> intro n <;>
    simp only [geo,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      ← Real.exp_nat_mul] <;> congr 1 <;> ring

def fee (δ : ℝ) (d : ℕ) := (d.factorial:ℝ) / δ^d * exp δ

theorem power_cost {δ : ℝ} (hd : 0 < δ) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^d ≤ fee δ d * exp (δ*x) := by
  have h := pow_div_factorial_le_exp (δ*(1+x)) (by positivity) d
  rw [mul_pow,mul_add,mul_one,Real.exp_add] at h
  unfold fee
  have hf : 0 < (d.factorial:ℝ) := by exact_mod_cast d.factorial_pos
  rw [div_le_iff₀ hf] at h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < δ^d)]
  linarith only [h]

theorem profile {δ a b : ℝ} (hd : 0 < δ) (ha : 2*δ ≤ a) (hb : a+2*δ ≤ b)
    (d : ℕ) {x : ℝ} (hx : 0 < x) :
    x^a * (1+|log x|)^d * (1+x)^(-b) ≤ fee δ d * exp (-δ * |log x|) := by
  have h : 0 < 1+x := by linarith
  have hu : 0 ≤ b := by linarith
  have hv := Real.log_nonneg (by linarith : 1 ≤ 1+x)
  have hw := Real.log_le_log hx (by linarith : x ≤ 1+x)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_cost hd d (abs_nonneg _)) (by positivity : 0 ≤ x^a))
    (by positivity))
  rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos h,mul_left_comm, mul_assoc,
    ← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold fee; positivity)
  rw [exp_le_exp]
  rcases le_total 0 (log x) with he|he
  · rw [abs_of_nonneg he]
    nlinarith
  · rw [abs_of_nonpos he]
    nlinarith

def center (T : ℝ) := ⌊log T / log 2⌋

theorem shift {δ T : ℝ} (hd : 0 < δ) (hT : 0 < T) (m : ℤ) :
    exp (-δ * |log (scale m/T)|) ≤ exp (δ*log 2) * geo δ (m-center T) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h₁ := (le_div_iff₀ hl).mp (Int.floor_le (log T / log 2))
  have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (log T / log 2))
  rw [geo,← exp_add,exp_le_exp,log_div (scale_pos _).ne' hT.ne',scale,log_zpow,
    Int.cast_sub,center]
  have hu := abs_sub_le ((m:ℝ)*log 2) (log T) (↑⌊log T / log 2⌋ * log 2)
  rw [← sub_mul,abs_mul,abs_of_pos hl] at hu
  have hv := abs_of_nonneg (sub_nonneg.mpr h₁)
  rw [hv] at hu
  nlinarith

def term (a b : ℝ) (d : ℕ) (T : ℝ) (m : ℤ) :=
  (scale m)^a * (1+|log (scale m/T)|)^d * (1+scale m/T)^(-b)

set_option maxHeartbeats 800000 in
theorem dyadic_sum {a b : ℝ} (ha : 0 < a) (hb : a < b) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      Summable (term a b d T) ∧ (∑' m : ℤ, term a b d T m) ≤ C*T^a := by
  let δ := min a (b-a) / 2
  have hd : 0 < δ := by exact div_pos (lt_min ha (sub_pos.mpr hb)) (by norm_num)
  have hu : 2*δ ≤ a := by unfold δ; linarith [min_le_left a (b-a)]
  have hv : a+2*δ ≤ b := by unfold δ; linarith [min_le_right a (b-a)]
  have hf : 0 ≤ fee δ d := by unfold fee; positivity
  have hg : 0 ≤ ∑' m, geo δ m := tsum_nonneg fun _ => (exp_pos _).le
  refine ⟨fee δ d * exp (δ*log 2) * (∑' m, geo δ m),by positivity,?_⟩
  intro T hT
  let e := Equiv.subRight (center T)
  have he : Summable (fun m => geo δ (e m)) := e.summable_iff.mpr (geometric hd)
  have hs := he.mul_left (T^a * (fee δ d * exp (δ*log 2)))
  have ht (m) : term a b d T m ≤ T^a * (fee δ d * exp (δ*log 2)) * geo δ (e m) := by
    have hm := scale_pos m
    have h := (profile hd hu hv d (div_pos hm hT)).trans
      (mul_le_mul_of_nonneg_left (shift hd hT m) hf)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ T^a)
    rw [← mul_assoc,← mul_assoc,← Real.mul_rpow hT.le (div_pos hm hT).le,
      mul_div_cancel₀ _ hT.ne'] at h'
    simpa only [term,mul_assoc] using h'
  have ht' := Summable.of_nonneg_of_le (fun m => by
    have h := scale_pos m
    unfold term
    positivity) ht hs
  refine ⟨ht',(ht'.tsum_le_tsum ht hs).trans_eq ?_⟩
  rw [tsum_mul_left,e.tsum_eq]
  ring

end QuadraticTwists.DiffTrace.DyadicLog
