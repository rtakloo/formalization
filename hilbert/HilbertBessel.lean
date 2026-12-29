import HilbertWWCell
import Mathlib.Data.Real.Pi.Bounds

/-! §25. From the two classical Bessel inequalities to the dyadic
majorant used in WW. All constants are independent of the weight. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Real

theorem bessel_scaled {n : ℕ} (hn : 3 ≤ n) {A k z u : ℝ}
    (ha : 0 < A) (hk : 0 < k) (hz : 0 < z) (hkn : k ≤ 2*n)
    (h0 : u ≤ 1) (h1 : u ≤ (A*k/z)^n / n.factorial) :
    u*z^3 ≤ (A*exp 2)^3 := by
  have hfac : k^n / (n.factorial:ℝ) ≤ (exp 2)^n := by
    rw [← exp_nat_mul]
    exact (pow_div_factorial_le_exp k hk.le n).trans (exp_le_exp.mpr (by linarith))
  rcases le_total z (A*exp 2) with h|h
  · exact (mul_le_of_le_one_left (by positivity) h0).trans (pow_le_pow_left₀ hz.le h 3)
  have h2 : u ≤ (A*exp 2/z)^n := by
    apply h1.trans
    rw [div_pow,mul_pow,div_pow,mul_pow]
    calc
      _ = A^n * (k^n / (n.factorial:ℝ)) / z^n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
        (by positivity)
  have h3 := h2.trans (pow_le_pow_of_le_one (by positivity)
    (div_le_one_of_le₀ h hz.le) hn)
  rw [div_pow] at h3
  exact (le_div_iff₀ (by positivity)).mp h3

theorem bessel_shell {n : ℕ} (hn : 3 ≤ n) {t H u : ℝ}
    (ht : 0 < t) (hH : 0 < H) (hs : H ≤ 2*((n:ℝ)+1)^2*t)
    (hu : 0 ≤ u) (h0 : u ≤ 1) (h1 : u ≤ (2*π/√t)^n / n.factorial) :
    u ≤ (2*(2*π*exp 2))^3 * min 1 (H^(-3/2:ℝ)) := by
  let z := ((n:ℝ)+1)*√t
  have hz : 0 < z := by unfold z; positivity
  have hk : (n:ℝ)+1 ≤ 2*n := by have : (3:ℝ) ≤ n := by exact_mod_cast hn
                                linarith
  have he : 2*π*((n:ℝ)+1)/z = 2*π/√t := by unfold z; field_simp; ring
  have hb := bessel_scaled hn (show 0 < 2*π by positivity) (by positivity) hz hk h0
    (by rwa [he])
  have hsq : √H ≤ 2*z := by
    have hzz : z^2 = ((n:ℝ)+1)^2*t := by unfold z; rw [mul_pow,sq_sqrt ht.le]
    nlinarith [sq_sqrt hH.le,sqrt_nonneg H]
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min (h0.trans (one_le_pow₀ ?_)) ?_
  · nlinarith [pi_gt_three,add_one_le_exp 2]
  have hr : H^(-3/2:ℝ) = ((√H)^3)⁻¹ := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast hH.le,← rpow_neg hH.le]
    norm_num
  rw [hr,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg H) hsq 3) hu).trans ?_
  nlinarith only [hb]

end QuadraticTwists.Hilbert.Boxes
