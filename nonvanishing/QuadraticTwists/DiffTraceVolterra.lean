import QuadraticTwists.DiffTraceOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! §21.1, Volterra powers in the prime convolution. All interval
identities also hold with reversed endpoints. -/
noncomputable section
namespace QuadraticTwists.DiffTrace.Operator
open Rank MeasureTheory Finset
open scoped ContDiff

theorem kernel_integral (a x : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ y in x..a, g y*(y-x)^n) = (n.factorial:ℝ)*(J a)^[n+1] g x := by
  induction n generalizing g with
  | zero => simp [J]
  | succ n ih =>
    have hd (y : ℝ) : HasDerivAt (fun z => (z-x)^(n+1)) (((n:ℝ)+1)*(y-x)^n) y := by
      simpa using (((hasDerivAt_id' y).sub_const x).pow (n+1))
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := x) (b := a) (fun y _ => j_deriv hg.continuous a y) (fun y _ => hd y)
      (hg.continuous.neg.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun y => ((n:ℝ)+1)*(y-x)^n)).intervalIntegrable _ _)
    have e : J a g a = 0 := by simp [J]
    simp only [e,zero_mul,sub_self,zero_pow (Nat.succ_ne_zero n),mul_zero,sub_zero,neg_mul,
      intervalIntegral.integral_neg,zero_sub,neg_neg] at h
    simp_rw [mul_left_comm (J a g _) ((n:ℝ)+1),intervalIntegral.integral_const_mul] at h
    rw [← h,ih (j_smooth hg a),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      Function.iterate_succ_apply (J a) (n+1)]
    ring

theorem translation (a x : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ u in (0:ℝ)..a-x, u^n*g (x+u)) = (n.factorial:ℝ)*(J a)^[n+1] g x := by
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := a-x)
    (f := fun y => g y*(y-x)^n) x
  rw [zero_add, sub_add_cancel, kernel_integral a x n hg] at h
  simpa [add_comm x, mul_comm (g _)] using h

/-- The degree n+1 coefficient of (1-exp(-s u))/u gives
(-1)^n J^(n+1)/(n+1). -/
def kernel (n : ℕ) (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  ∫ u in (0:ℝ)..a-x, ((-1:ℝ)^n / (n+1).factorial) * (u^n*g (x+u))

theorem kernel_eq (n : ℕ) (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    kernel n a g = fun x => PowerSeries.coeff ℝ (n+1) logOne * (J a)^[n+1] g x := by
  funext x
  rw [kernel,intervalIntegral.integral_const_mul,translation a x n hg,logOne,
      PowerSeries.coeff_mk,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      pow_succ (-1:ℝ) (n+1),pow_succ (-1:ℝ) n]
  field_simp; ring

theorem iterate_smooth (a : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ ((J a)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact j_smooth ih a

theorem iterate_const (a c : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    (J a)^[n] (fun x => c*g x) = fun x => c * (J a)^[n] g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext x
    exact intervalIntegral.integral_const_mul _ _

def step : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0 => fun _ _ _ => 0
  | n+1 => kernel n

/-- Coefficient of degree n after k ordered kernel insertions. -/
def paths (a : ℝ) (g : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, n => fun x => if n = 0 then g x else 0
  | k+1, n => fun x => ∑ p ∈ antidiagonal n, step p.1 a (paths a g k p.2) x

theorem paths_eq (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k n : ℕ) :
    paths a g k n = fun x => PowerSeries.coeff ℝ n (logOne^k) * (J a)^[n] g x := by
  induction k generalizing n with
  | zero =>
    funext x
    by_cases hn : n = 0 <;> simp [paths,hn,PowerSeries.coeff_one]
  | succ k ih =>
    funext x
    rw [paths,pow_succ',PowerSeries.coeff_mul,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [ih]
    obtain ⟨m,l⟩ := p
    rw [mem_antidiagonal] at hp
    change m + l = n at hp
    subst n
    cases m with
    | zero => simp [step,logOne]
    | succ m =>
      simp only [step]
      rw [kernel_eq m a (contDiff_const.mul (iterate_smooth a l hg)),
        iterate_const,Function.iterate_add_apply (J a) (m+1) l]
      ring

def exponential (a : ℝ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), paths a g k n x / k.factorial

theorem exponential_eq (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    exponential a g n = fun x => total n * (J a)^[n] g x := by
  funext x
  rw [exponential,total,sum_mul]
  exact sum_congr rfl fun k _ => by rw [paths_eq a hg,term]; ring

theorem bivariate (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (d : ℕ) (s t x : ℝ) :
    (∑ m ∈ range (d+2), ∑ n ∈ range (d+2),
      s^m * t^n * exponential a (exponential a g n) m x) =
      g x + (s+t)*J a g x + s*t*J a (J a g) x := by
  rw [← profile_sum a g s t x d]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [exponential_eq a hg,exponential_eq a (contDiff_const.mul (iterate_smooth a n hg)),
      iterate_const,Function.iterate_add_apply]
  ring

end QuadraticTwists.DiffTrace.Operator
