import QuadraticTwists.CrossCharacter

/-! # Theorem 20.3. Individual polylogarithmic conductors

Reduce this special case to the two separate growth hypotheses.
The logarithmic estimate holds without any fixed choice of twists. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Filter Topology Real TraceError DirichletCharacter Finset

theorem polylog_subpower {q k : ℕ → ℝ} {A : ℝ}
    (hk : Tendsto k atTop atTop) (hq : ∀ n, 1 ≤ q n)
    (h : ∀ᶠ n in atTop, q n ≤ (log (k n))^A) :
    Tendsto (fun n => log (q n) / log (k n)) atTop (𝓝 0) := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp hk)).const_mul A
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    exact div_nonneg (Real.log_nonneg (hq n)) (Real.log_nonneg hn)
  filter_upwards [h,hk.eventually (eventually_gt_atTop 1)] with n hn hn'
  have hh := Real.log_le_log (zero_lt_one.trans_le (hq n)) hn
  rw [Real.log_rpow (Real.log_pos hn')] at hh
  change log (q n) / log (k n) ≤ A * (log (log (k n)) / log (k n))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Real.log_pos hn').le

/-- This conductor bound is independent of the fixed test set. -/
theorem product_le (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ((analyticPair R P hp).ψ.conductor:ℝ) ≤ (R.D₁.q:ℝ)*R.D₂.q := by
  have hd : (analyticPair R P hp).ψ.conductor ∣ R.D₁.q * R.D₂.q :=
    conductor_dvd_level _
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos R.D₁.positive R.D₂.positive) hd

theorem polylog_product (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {A : ℝ}
    (h₁ : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ (log (K (left (R k))))^A)
    (h₂ : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ (log (K (left (R k))))^A) :
    ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤
      (log (K (left (R k))))^(2*A) := by
  filter_upwards [h₁,h₂] with k hi hj
  have hL := Real.log_pos (weight_gt (left (R k)))
  rw [two_mul,Real.rpow_add hL]
  exact (product_le (R k) P hp).trans (mul_le_mul hi hj (by positivity) (by positivity))

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
