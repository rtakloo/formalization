import HilbertTraceCost

/-! §28. Control support and the absolute cost simultaneously. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real

theorem range_loss {K R θ M : ℝ} {J : ℕ} (hk : 1 < K) (hr : 1 ≤ R)
    (he : log (log K) = R) (hm : M ≤ 2*R) (hj : (J:ℝ) ≤ 2*R^2)
    (ht : 148 ≤ θ*R^2) :
    exp (12*M) * (K ^ (1/R^4:ℝ))^(2*J) ≤ K^θ := by
  have hk' := zero_lt_one.trans hk
  have hr' : 0 < R := by linarith
  have hl := log_pos hk
  have hex : exp R = log K := by rw [← he,exp_log hl]
  have hb := pow_div_factorial_le_exp R hr'.le 3
  rw [hex] at hb
  norm_num [Nat.factorial] at hb
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow,log_rpow hk',log_rpow hk']
  push_cast
  have h1 : 12*M*R^2 ≤ 144*log K := by
    nlinarith only [hb,mul_le_mul_of_nonneg_right hm (sq_nonneg R)]
  have h2 : (2*(J:ℝ))*(1/R^4*log K)*R^2 ≤ 4*log K := by
    field_simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ log K*R^2 by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R^2)
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_right ht hl.le]

theorem absorb {P : Type} [Fintype P] {p : P → ℝ} (hp : ∀ j, 2 ≤ p j)
    (r : Finset P) {X K Y M D : ℝ} {J : ℕ}
    (hx : 1 < X) (hk : X^3 ≤ K) (hy : 4 ≤ Y) (hr : ∀ j ∈ r, p j ≤ Y)
    (hm : (∑ j, 1/p j) ≤ M) (hj : 0 < (J:ℝ)) (hJ : 4*M ≤ J)
    (hl : exp (12*M) * Y^(2*J) ≤ X) (hd : 0 ≤ D) :
    X^2 * Y^(2*J) ≤ K ∧
    (cap p * √X * divCap p)^2 * (1+(2/J)*∑ j ∈ r, |1/√(p j)|)^(2*J) * (D/K) ≤ D/X := by
  have xp := zero_lt_one.trans hx
  have kp : 0 < K := lt_of_lt_of_le (by positivity) hk
  have yp : 0 < Y := by linarith
  have m0 : 0 ≤ M := (sum_nonneg fun j _ => by have := hp j; exact div_nonneg zero_le_one (by linarith)).trans hm
  have yl : Y^(2*J) ≤ X := (le_mul_of_one_le_left (by positivity)
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 12*M))).trans hl
  constructor
  · exact (mul_le_mul_of_nonneg_left yl (sq_nonneg X)).trans (by nlinarith)
  obtain ⟨a,b⟩ := euler_cost hp hm
  have c := amplifier_cost hp r hy hr hm hj hJ
  have ha : (cap p * √X * divCap p)^2 ≤ exp (12*M) * X := by
    rw [mul_right_comm, mul_pow,sq_sqrt xp.le,show 12*M = (6*M)+(6*M) by ring,exp_add,← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a b 2) xp.le
  have ht := mul_le_mul ha (pow_le_pow_left₀ (by positivity) c (2*J))
    (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right ht (div_nonneg hd kp.le)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ kp xp]
  nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ D*X^2 by positivity),
    mul_le_mul_of_nonneg_left hk hd]

end QuadraticTwists.Hilbert.Hecke
