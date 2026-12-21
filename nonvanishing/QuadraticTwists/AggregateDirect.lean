import QuadraticTwists.Aggregate

/-! # The summation of §8 with the leading term bounded directly

The packet decomposition is one way to estimate the finite leading sum.
Any bound of the same strength does as well, and the diagonal and the
saddle remainder are summed exactly as before.
-/
noncomputable section
namespace QuadraticTwists.Aggregate
open Finset Real

variable {K q R B : ℝ} {β : ℕ → ℝ} {E diag : ℕ → ℝ} {sadd : ℕ → ℕ → ℝ}

/-- The diagonal part, with the bound supplied termwise. -/
theorem diagonal_part (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hdiag : ∀ r ∈ indices R, |diag r| ≤ B/K) (hβ : ∀ r, |β r| ≤ 1) :
    |test R β diag| ≤ B * scale K q R := by
  have hK' : 0 < K := by linarith
  have hb : 0 ≤ B := by linarith
  calc
    _ ≤ ∑ _r ∈ indices R, B/K :=
      (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun r hr => (bounded_factor (hβ r)).trans (hdiag r hr))
    _ ≤ R*(B/K) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_indices (by linarith)) (by positivity)
    _ = B*(R/K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (diagonal_scale hK hq hR h) hb

/-- The saddle remainder, with the bound supplied termwise. -/
theorem error_part (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (herr : ∀ u ∈ indices R, ∀ v ∈ indices (R/u),
      |sadd u v| ≤ B * K^(-(3/2:ℝ)) * q^2 * (√(v:ℝ)/(u:ℝ)))
    (hβ : ∀ r, |β r| ≤ 1) :
    |∑ u ∈ indices R, ∑ v ∈ indices (R/u), β (u*v) * sadd u v| ≤
      B * scale K q R * Z := by
  have hK' : 0 < K := by linarith
  have hb : 0 ≤ B := by linarith
  have hs := scale_pos (K := K) (q := q) (R := R) hK' (by linarith) (by linarith)
  set A := B * K^(-(3/2:ℝ)) * q^2 with hA
  have ha : 0 ≤ A := by rw [hA]; positivity
  calc
    _ ≤ A * (∑ u ∈ indices R, ∑ v ∈ indices (R/u), √(v:ℝ)/(u:ℝ)) := by
      rw [Finset.mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro u hu
      rw [Finset.mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro v hv
      exact (bounded_factor (hβ (u*v))).trans (herr u hu v hv)
    _ ≤ A * (R*√R*Z) := mul_le_mul_of_nonneg_left (saddle_sum (by linarith)) ha
    _ = B * (K^(-(3/2:ℝ))*q^2*(R*√R)) * Z := by rw [hA]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hb) Z_nonneg
      exact (saddle_scale hK hq hR h).trans
        (mul_le_of_le_one_right hs.le (Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num)))

/-- **The finite summation of §8 from a direct leading estimate.** -/
theorem finite_bound_of_leading {L : (ℕ → ℝ) → ℝ}
    (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hsplit : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      dual R β E = test R β diag +
        (∑ u ∈ indices R, ∑ v ∈ indices (R/u), β (u*v) * sadd u v) + L β)
    (hdiag : ∀ r ∈ indices R, |diag r| ≤ B/K)
    (herr : ∀ u ∈ indices R, ∀ v ∈ indices (R/u),
      |sadd u v| ≤ B * K^(-(3/2:ℝ)) * q^2 * (√(v:ℝ)/(u:ℝ)))
    (hlead : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) → |L β| ≤ B^2 * scale K q R * Z^2) :
    weighted R E ≤ B^2 * (1 + Z + Z^2) * scale K q R := by
  apply duality
  intro β hβ
  rw [hsplit β hβ]
  have hs := scale_pos (K := K) (q := q) (R := R) (by linarith) (by linarith) (by linarith)
  have hz := Z_nonneg
  have hbb : B ≤ B^2 := by nlinarith
  have hd := (le_abs_self _).trans (diagonal_part hK hq hR hB h hdiag hβ)
  have hr := (le_abs_self _).trans (error_part hK hq hR hB h herr hβ)
  have hl := (le_abs_self _).trans (hlead β hβ)
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hbb hs.le)
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbb hs.le) hz)
  linarith only [hd',hr',hl]

/-- The same, with the ε-loss absorbed as in `weighted_bound`. -/
theorem weighted_bound_of_leading {ε C : ℝ} {L : (ℕ → ℝ) → ℝ}
    (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hC : 1 ≤ C) (hε : 0 < ε)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hsplit : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      dual R β E = test R β diag +
        (∑ u ∈ indices R, ∑ v ∈ indices (R/u), β (u*v) * sadd u v) + L β)
    (hdiag : ∀ r ∈ indices R, |diag r| ≤ (C*K^(ε/2))/K)
    (herr : ∀ u ∈ indices R, ∀ v ∈ indices (R/u),
      |sadd u v| ≤ (C*K^(ε/2)) * K^(-(3/2:ℝ)) * q^2 * (√(v:ℝ)/(u:ℝ)))
    (hlead : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      |L β| ≤ (C*K^(ε/2))^2 * scale K q R * Z^2) :
    weighted R E ≤ constant C * K^(-(1/3:ℝ)+ε) * q^(2/3:ℝ) * √R := by
  have hb := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow hK (by positivity : 0 ≤ ε/2))
  have hk : 0 < K := by linarith
  refine (finite_bound_of_leading hK hq hR hb h hsplit hdiag herr hlead).trans_eq ?_
  unfold constant scale
  rw [mul_pow,← Real.rpow_mul_natCast hk.le,show ε/2*(↑(2:ℕ):ℝ)=ε by push_cast; ring,
      Real.rpow_add hk]
  ring

end QuadraticTwists.Aggregate
