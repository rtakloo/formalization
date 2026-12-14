import QuadraticTwists.Cost
import Mathlib.NumberTheory.ArithmeticFunction

/-! # A uniform divisor bound from the prime factorization -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Cost
open Real Finset TraceError

/-- Bernoulli's inequality bounds all prime power exponents at once. -/
theorem exponent_bound {x d : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ d) (h : 1 ≤ d * (x-1)) (k : ℕ) :
    (k:ℝ) + 1 ≤ d * x^k := by
  have hb := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) k
  rw [show 1+(x-1) = x by ring] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hd))
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem prime_cost {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((k+1:ℕ):ℝ) ≤ (if p < ⌈(2:ℝ)^t⁻¹⌉₊ then 1+((2:ℝ)^t-1)⁻¹ else 1) *
      ((p:ℝ)^k)^t := by
  have h₂ : 1 < (2:ℝ)^t := Real.one_lt_rpow (by norm_num) ht
  have hp' : (2:ℝ)^t ≤ (p:ℝ)^t :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) ht.le
  rw [Nat.cast_add,Nat.cast_one,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_comm (k:ℝ) t,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  apply exponent_bound (h₂.le.trans hp')
  · have : 0 < (2:ℝ)^t-1 := by linarith
    split
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_rfl
  · split
    · have ha : 0 < (2:ℝ)^t-1 := by linarith
      calc
        _ = ((2:ℝ)^t-1)⁻¹ * ((2:ℝ)^t-1) := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ _ := by
          gcongr
          linarith
    · rename_i h
      have h₀ := (Nat.le_ceil ((2:ℝ)^t⁻¹)).trans (Nat.cast_le.mpr (not_lt.mp h))
      have h₁ := Real.rpow_le_rpow (by positivity) h₀ ht.le
      rw [Real.rpow_inv_rpow (by norm_num) ht.ne'] at h₁
      linarith

theorem tau_product {n : ℕ} (hn : n ≠ 0) :
    tau n = ∏ p ∈ n.primeFactors, ((n.factorization p + 1:ℕ):ℝ) := by
  rw [tau,← Nat.map_div_right_divisors,Finset.card_map,Nat.card_divisors hn,Nat.cast_prod]

/-- The implied constant is independent of the integer and the twist.
Only primes smaller than the ceiling of 2^(1/t) incur an extra factor. -/
theorem divisorBound : DivisorBound := by
  intro t ht
  let M := ⌈(2:ℝ)^t⁻¹⌉₊
  let d := 1+((2:ℝ)^t-1)⁻¹
  have h₀ : 0 < (2:ℝ)^t-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ht)
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have hd' := zero_lt_one.trans_le hd
  refine ⟨d^M, by positivity, ?_⟩
  intro n hn
  have hf : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)) = (n:ℝ) := by
    have he : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n :=
      Nat.factorization_prod_pow_eq_self hn.ne'
    exact_mod_cast he
  rw [tau_product hn.ne']
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < M then d else 1) * ((p:ℝ)^n.factorization p)^t := by
      apply Finset.prod_le_prod (fun p _ => by positivity)
      exact fun p hp => prime_cost ht (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Real.finset_prod_rpow _ _ (fun p _ => by positivity),
        hf,Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ hd
      apply le_trans _ (Finset.card_range M).le
      exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)

end QuadraticTwists.Arithmetic.Cost
