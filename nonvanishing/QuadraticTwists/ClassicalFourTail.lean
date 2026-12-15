import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The noncompact term in Lemma 4.1
Equation (6.2) of Balkanova–Frolenkov with ε = 1/4 has parameter K/4.
The reduction below gives every negative half-integral power of K.
-/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Real

def bfBound (D c K r : ℝ) :=
  D * Real.exp (-(c*(K/4)/√r)) *
    (r^(1/4:ℝ) / (r^(1/4:ℝ)*(K/4)^(1/2:ℝ)) + r^(3/4:ℝ)/(K/4)^(3/2:ℝ))

def decayConstant (D c : ℝ) (n : ℕ) := 5 * D * (n.factorial:ℝ) / (c/4)^n

theorem bf_rapid {D c K r : ℝ} (hD : 0 < D) (hc : 0 < c) (hr : 1 ≤ r)
    (hrK : r ≤ K) (hK : 16 ≤ K) (n : ℕ) :
    bfBound D c K r ≤ decayConstant D c n / (√K)^n := by
  have hp : 0 < K := by linarith
  have hq : 0 < r := by linarith
  have h₁ : 1 ≤ K/4 := by linarith
  have hb : r^(1/4:ℝ) / (r^(1/4:ℝ)*(K/4)^(1/2:ℝ)) + r^(3/4:ℝ)/(K/4)^(3/2:ℝ) ≤ 5 := by
    have ha : r^(1/4:ℝ) / (r^(1/4:ℝ)*(K/4)^(1/2:ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow h₁ (by norm_num)))
    have ht : r^(3/4:ℝ)/(K/4)^(3/2:ℝ) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have he : r^(3/4:ℝ) ≤ r := by
        simpa using Real.rpow_le_rpow_of_exponent_le hr (show (3/4:ℝ) ≤ 1 by norm_num)
      have hh : K/4 ≤ (K/4)^(3/2:ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le h₁ (show (1:ℝ) ≤ 3/2 by norm_num)
      linarith
    linarith
  have harg : (c/4)*√K ≤ c*(K/4)/√r := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrK) (show 0 ≤ c/4*√K by positivity)).trans
    rw [mul_assoc,Real.mul_self_sqrt hp.le]
    exact le_of_eq (by ring)
  have he := (Real.pow_div_factorial_le_exp (c/4*√K) (show 0 ≤ c/4*√K by positivity) n).trans
    (Real.exp_le_exp.mpr harg)
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [mul_pow,div_le_iff₀ hf] at he
  unfold bfBound
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  rw [decayConstant,Real.exp_neg,div_div,le_div_iff₀ (by positivity)]
  have htt : 0 < Real.exp (c*(K/4)/√r) := Real.exp_pos _
  rw [show D * (Real.exp (c*(K/4)/√r))⁻¹ * 5 * ((c/4)^n * (√K)^n) =
      5*D*((c/4)^n * (√K)^n) / Real.exp (c*(K/4)/√r) by ring,div_le_iff₀ htt]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 5 * D by positivity)]

end QuadraticTwists.ClassicalFour
