import HilbertShortTrace

/-! §28. The variance comparison at the manuscript cutoffs with explicit
error. The lower cutoff Y ≥ 4 follows already from R ≥ 240. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Hilbert.Primes
variable {P ι : Type} [Fintype P] [DecidableEq P]

theorem cutoff_large {K R : ℝ} (hk : 1 < K) (he : log (log K) = R) (hr : 240 ≤ R) :
    4 ≤ K^(1/R^4:ℝ) := by
  have h : 0 < R := by linarith
  have hl := pow_div_factorial_le_exp R h.le 5
  rw [show exp R = log K by rw [← he,exp_log (log_pos hk)]] at hl
  norm_num [Nat.factorial] at hl
  rw [rpow_def_of_pos (zero_lt_one.trans hk)]
  have h2 : 2 ≤ log K * (1/R^4) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    nlinarith only [hl,mul_le_mul_of_nonneg_right hr (show 0 ≤ R^4 by positivity)]
  apply le_trans _ (exp_le_exp.mpr h2)
  rw [show (2:ℝ) = 1 + 1 by norm_num,exp_add]
  nlinarith [add_one_le_exp 1]

theorem short_bound {p : P → ℝ} (hp : ∀ j, 2 ≤ p j) (r : Finset P)
    {K R θ B D A : ℝ} (hk : 1 < K) (he : log (log K) = R) (hR : 240 ≤ R)
    (ht : 0 < θ) (ht' : θ < 1/3) (hθ : 148 ≤ θ*R^2) (ha : 0 ≤ A) (hA : A ≤ R)
    (hr : ∀ j ∈ r, p j ≤ K^(1/R^4:ℝ))
    (hm : (∑ j, 1/p j) ≤ R+A) (hd : 0 ≤ D)
    (s : Finset ι) (v : ι → ℝ) (t : ι → P → ℝ)
    (tr : ∀ k : P → ℕ, 1 ≤ size p k → size p k ≤ K →
      |(∑ i ∈ s, v i * basis k (t i)) - B * (if k = 0 then 1 else 0)| ≤
        D * K^(-3+1/4:ℝ) * (size p k)^(3/2+1/4:ℝ)) :
    |(∑ i ∈ s, v i * (∑ j ∈ r, 1/√(p j)*t i j)^2) - B * ∑ j ∈ r, 1/p j| ≤
      4*D/K^θ := by
  let X := K^θ
  let Y := K^(1/R^4:ℝ)
  let M := R+A
  have kp := zero_lt_one.trans hk
  have xm : X^3 ≤ K := by
    unfold X
    rw [← rpow_mul_natCast kp.le]
    apply rpow_le_self_of_one_le hk.le
    norm_num
    linarith
  have xp : 1 < X := one_lt_rpow hk ht
  have yp : 4 ≤ Y := cutoff_large hk he hR
  have mp : 0 < M := by unfold M; linarith
  have hl : exp (12*M) * Y^2 ≤ X := range_loss (J := 1) hk (by linarith : 1 ≤ R)
    he (show M ≤ 2*R by unfold M; linarith) (by norm_num; nlinarith) hθ
  have hy : Y^2 ≤ X := (le_mul_of_one_le_left (sq_nonneg Y)
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 12*M))).trans hl
  have hY : Y^2 ≤ K := hy.trans (rpow_le_self_of_one_le hk.le (by linarith))
  have hM : M^2 ≤ exp (12*M) := by
    rw [show 12*M = 6*M+6*M by ring,exp_add,← sq]
    exact pow_le_pow_left₀ mp.le (by linarith [add_one_le_exp (6*M)]) 2
  have hcost := (mul_le_mul hM (show Y ≤ Y^2 by nlinarith) (by linarith)
    (exp_pos _).le).trans hl
  apply (short_trace hp r hk.le (by linarith : 0 ≤ Y) hr hY hm hd s v t tr).trans
  change _ ≤ 4*D/X
  rw [← mul_div_assoc,div_le_div_iff₀ kp (zero_lt_one.trans xp)]
  have h2 : X^2 ≤ K := le_trans (by nlinarith [mul_le_mul_of_nonneg_left xp.le (sq_nonneg X)]) xm
  unfold M at hcost
  nlinarith only [mul_le_mul_of_nonneg_left hcost (show 0 ≤ D*X by unfold X; positivity),
    mul_le_mul_of_nonneg_left h2 hd]

end QuadraticTwists.Hilbert.Hecke
