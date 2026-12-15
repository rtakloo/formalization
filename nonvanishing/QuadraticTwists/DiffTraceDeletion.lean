import QuadraticTwists.DiffTraceDouble
import Mathlib.NumberTheory.ArithmeticFunction
/-! The differentiated finite Euler product on the far left
line of §21.1. The estimate retains the divisor count. -/

noncomputable section
namespace QuadraticTwists.DiffTrace
open Finset

def finitePart (q : ℕ) (s : ℂ) :=
  ∏ p ∈ q.primeFactors, (1 - Complex.exp (-(Real.log p:ℂ)*s))

def freq (A : Finset ℕ) := ∑ p ∈ A, Real.log p

theorem finite_expansion (q : ℕ) (s : ℂ) :
    finitePart q s = ∑ A ∈ q.primeFactors.powerset,
      (-1:ℂ)^A.card * Complex.exp (-(freq A:ℂ)*s) := by
  unfold finitePart
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_neg,← Complex.exp_sum,← sum_mul,sum_neg_distrib,freq,Complex.ofReal_sum]

theorem freq_range {q : ℕ} (hq : q ≠ 0) {A : Finset ℕ} (h : A ∈ q.primeFactors.powerset) :
    0 ≤ freq A ∧ freq A ≤ Real.log q := by
  have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp h)).trans
    (Nat.prod_primeFactors_dvd q)
  have hp : 0 < (∏ p ∈ A, p : ℕ) := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq)
  have h' : freq A = Real.log (∏ p ∈ A, p : ℕ) := by
    rw [Nat.cast_prod,Real.log_prod]
    · rfl
    intro p hP
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_powerset.mp h hP)).ne_zero
  rw [h']
  exact ⟨Real.log_nonneg (by exact_mod_cast hp),Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)⟩

theorem support_card {q : ℕ} (hq : q ≠ 0) :
    q.primeFactors.powerset.card ≤ q.divisors.card := by
  rw [card_powerset,Nat.card_divisors hq,← prod_const]
  apply prod_le_prod (by intros; exact Nat.zero_le _)
  intro p hp
  rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hp
  omega

theorem exp_deriv_sum (A : Finset (Finset ℕ)) (s : ℂ) (b : ℕ) :
    iteratedDeriv b (fun z => ∑ a ∈ A, (-1:ℂ)^a.card * Complex.exp (-(freq a:ℂ)*z)) s =
      ∑ a ∈ A, (-1:ℂ)^a.card * ((-(freq a:ℂ))^b * Complex.exp (-(freq a:ℂ)*s)) := by
  induction A using Finset.induction_on with
  | empty =>
    have h (i : ℕ) : iteratedDeriv i (fun _ : ℂ => (0:ℂ)) = fun _ => 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iteratedDeriv_succ,ih]; ext; simp
    simp [h]
  | insert a A ha ih =>
    simp_rw [sum_insert ha]
    have he : AnalyticAt ℂ (fun z => Complex.exp (-(freq a:ℂ)*z)) s := by fun_prop
    have hf : AnalyticAt ℂ (fun z => (-1:ℂ)^a.card * Complex.exp (-(freq a:ℂ)*z)) s := by fun_prop
    have hg : AnalyticAt ℂ (fun z => ∑ a ∈ A,
      (-1:ℂ)^a.card * Complex.exp (-(freq a:ℂ)*z)) s := by fun_prop
    erw [iteratedDeriv_add (n:=b) hf.contDiffAt hg.contDiffAt,
      iteratedDeriv_const_mul he.contDiffAt, iteratedDeriv_cexp_const_mul, ih]

theorem finite_left {q : ℕ} (hq : q ≠ 0) {C : ℝ} (hC : 1 ≤ C)
    {s : ℂ} (hs : s.re = 1-C) (b : ℕ) :
    ‖iteratedDeriv b (finitePart q) s‖ ≤
      q.divisors.card * ((Real.log q)^b * (q:ℝ)^(C-1)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hl := Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hq)
  rw [show finitePart q = _ from funext (finite_expansion q),exp_deriv_sum]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_card hq))
    (show 0 ≤ (Real.log q)^b * (q:ℝ)^(C-1) by positivity))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro A hA
  obtain ⟨hn,hu⟩ := freq_range hq hA
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul,norm_pow,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg hn,Complex.norm_exp,Real.rpow_def_of_pos hp]
  refine mul_le_mul (pow_le_pow_left₀ hn hu b) (Real.exp_le_exp.mpr ?_)
    (by positivity) (by positivity)
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,Complex.ofReal_re,
    neg_zero,zero_mul,sub_zero,hs]
  nlinarith

end QuadraticTwists.DiffTrace
