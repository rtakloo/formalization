import QuadraticTwists.Rank
import Mathlib.RingTheory.PowerSeries.Basic

/-! §21.1, formal operator exponential. Euler differentiation gives
a recurrence for the contribution of each number of ordered primes. -/
noncomputable section
namespace QuadraticTwists.DiffTrace.Operator
open PowerSeries Finset

def logOne : PowerSeries ℝ := mk fun n => (-1:ℝ)^(n+1)/n

def euler (f : PowerSeries ℝ) : PowerSeries ℝ := mk fun n => (n:ℝ) * coeff ℝ n f

theorem euler_mul (f g : PowerSeries ℝ) : euler (f*g) = euler f*g + f*euler g := by
  ext n
  simp only [euler,map_add,coeff_mk,coeff_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h : (n:ℝ) = p.1 + p.2 := by exact_mod_cast (mem_antidiagonal.mp hp).symm
  rw [h]; ring

theorem log_deriv : (1+PowerSeries.X)*euler logOne = (PowerSeries.X:PowerSeries ℝ) := by
  ext n
  rw [add_mul,one_mul,map_add]
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [euler,logOne,coeff_mk]
    cases n with
    | zero => norm_num
    | succ n =>
      rw [coeff_X,if_neg (by omega)]
      push_cast
      rw [pow_succ (-1) (n+1+1)]
      field_simp
      ring

theorem euler_pow (k : ℕ) :
    (1+PowerSeries.X)*euler (logOne^(k+1)) = C ℝ (k+1:ℝ) * (PowerSeries.X*logOne^k) := by
  induction k with
  | zero => simpa using log_deriv
  | succ k ih =>
    rw [pow_succ logOne (k+1),euler_mul,mul_add,← mul_assoc,ih,
      mul_left_comm (1+PowerSeries.X) (logOne^(k+1)),log_deriv,Nat.cast_succ]
    simp only [map_add,map_one]
    rw [pow_succ]
    ring

def term (n k : ℕ) := coeff ℝ n (logOne^k) / k.factorial

theorem term_recur (n k : ℕ) :
    ((n:ℝ)+1) * term (n+1) (k+1) + n * term n (k+1) = term n k := by
  have h := congrArg (coeff ℝ (n+1)) (euler_pow k)
  rw [add_mul,one_mul,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_succ_X_mul] at h
  simp only [euler,coeff_mk,Nat.cast_succ] at h
  unfold term
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  rw [h]; ring

theorem term_vanish {n k : ℕ} (h : n < k) : term n k = 0 := by
  have hd : (PowerSeries.X:PowerSeries ℝ) ∣ logOne := X_dvd_iff.mpr (by simp [logOne])
  have h' := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hd k)
  simp [term,h' n h]

theorem ordered (n k : ℕ) :
    term n k =
      (∑ l ∈ finsuppAntidiag (range k) n, ∏ i ∈ range k, (-1:ℝ)^(l i+1)/(l i:ℝ)) /
        k.factorial := by
  unfold term
  rw [coeff_pow]; simp only [logOne,coeff_mk]

def total (n : ℕ) := ∑ k ∈ range (n+1), term n k

theorem total_recur (n : ℕ) :
    ((n:ℝ)+1)*total (n+1) + n*total n = total n := by
  have ht (i : ℕ) : (i:ℝ) * term i 0 = 0 := by simp [term,coeff_one]
  have h := Finset.sum_congr (s₁ := range (n+1)) rfl (fun k _ => term_recur n k)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have e : ∑ k ∈ range (n+1), term (n+1) (k+1) = total (n+1) - term (n+1) 0 := by
    unfold total
    rw [sum_range_succ' (term (n+1)) (n+1),add_sub_cancel_right]
  have e' : ∑ k ∈ range (n+1), term n (k+1) = total n - term n 0 := by
    have r := sum_range_succ' (term n) (n+1)
    rw [sum_range_succ (term n),term_vanish (by omega : n < n+1),add_zero] at r
    unfold total; linarith
  rw [e,e'] at h
  have ht' := ht (n+1)
  rw [Nat.cast_succ] at ht'
  change _ = total n at h
  linarith [ht n]

theorem total_eq (n : ℕ) : total n = if n ≤ 1 then 1 else 0 := by
  induction n with
  | zero => simp [total,term]
  | succ n ih =>
    have h := total_recur n
    rw [ih] at h
    by_cases hn : n = 0
    · subst n; norm_num at h ⊢; exact h
    rw [if_neg (show ¬ n+1 ≤ 1 by omega)]
    apply (mul_eq_zero.mp (show ((n:ℝ)+1)*total (n+1) = 0 from ?_)).resolve_left (by positivity)
    by_cases h1 : n = 1
    · subst n; norm_num at h ⊢; exact h
    rw [if_neg (by omega)] at h; linarith

open Rank
/-- The action of the two ordered-prime exponentials on one profile.
The first moment is obtained by taking t=0. -/
theorem profile_sum (a : ℝ) (g : ℝ → ℝ) (s t x : ℝ) (d : ℕ) :
    (∑ m ∈ range (d+2), ∑ n ∈ range (d+2),
      total m * total n * s^m * t^n * (J a)^[m+n] g x) =
    g x + (s+t)*J a g x + s*t*J a (J a g) x := by
  simp only [total_eq]
  rw [show d+2 = (d+1)+1 by omega]
  simp_rw [sum_range_succ' _ (d+1),sum_range_succ' _ d]
  simp [Function.iterate_succ_apply]
  ring

end QuadraticTwists.DiffTrace.Operator
