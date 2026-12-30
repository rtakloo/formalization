import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §3, Lemma 3.2. Normalize a branch phase sum and control the effect of
the local convergence factor and the proportion of first-order lifts. -/

namespace Manin

variable {r q C D : ℝ} {L a b B : ℂ} {n : ℕ}

theorem sq_le_mul_sqrt (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 2 ≤ r * Real.sqrt r := by
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (by rw [sq]; exact mul_le_of_le_one_right hr hr1)) hr

theorem inv_mul_sqrt_inv_eq_rpow (hq : 0 < q) :
    q⁻¹ * Real.sqrt q⁻¹ = q ^ (-(1 + (1 / 2 : ℝ))) := by
  rw [Real.sqrt_eq_rpow, Real.inv_rpow hq.le, Real.rpow_neg hq.le, Real.rpow_add hq,
    Real.rpow_one, mul_inv]

/-- A branch may have zero main term. The same constant works for all
phases of norm at most one. -/
theorem norm_branch_coefficient (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : ‖L - 1‖ ≤ C * r) (ha : ‖a‖ ≤ 1)
    (hb : ‖b - a‖ ≤ D * Real.sqrt r) :
    ‖L * (1 - (r : ℂ)) * r * b - a * r‖ ≤ (C + 1) * (D + 1) * (r * Real.sqrt r) := by
  let M := L * (1 - (r : ℂ))
  have hr' : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
  have hf : ‖1 - (r : ℂ)‖ = 1 - r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
  have hM : ‖M‖ ≤ C + 1 := by
    rw [show M = L * (1 - (r : ℂ)) from rfl, norm_mul, hf]
    refine (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ hr)).trans ?_
    calc
      _ = ‖L - 1 + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖L - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ C + 1 := by
        rw [norm_one]
        exact add_le_add_right (hL.trans (mul_le_of_le_one_right hC hr1)) _
  have he : ‖M - 1‖ ≤ (C + 1) * r := by
    rw [show M - 1 = (L - 1) * (1 - (r : ℂ)) - r by unfold M; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hf, hr', add_mul, one_mul]
    exact add_le_add_right
      ((mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ hr)).trans hL) _
  rw [show L * (1 - (r : ℂ)) * r * b - a * r =
    M * r * (b - a) + (M - 1) * a * r by unfold M; ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, hr']
  calc
    _ ≤ (C + 1) * r * (D * Real.sqrt r) + (C + 1) * r * 1 * r := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg _) hr)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hr)
            (mul_nonneg hD (Real.sqrt_nonneg r)))
      · gcongr
    _ = (C + 1) * r * (D * Real.sqrt r) + (C + 1) * r ^ 2 := by ring
    _ ≤ (C + 1) * r * (D * Real.sqrt r) + (C + 1) * (r * Real.sqrt r) := by
      gcongr
      exact sq_le_mul_sqrt hr hr1
    _ = _ := by ring

/-- Divide the phase estimate by the size of a branch of dimension n-1. -/
theorem normalize_branch_sum (hq : 0 < q)
    (hB : ‖B - a * (q : ℂ) ^ (n - 1)‖ ≤ D * q ^ (n - 1) * Real.sqrt q⁻¹) :
    ‖B / (q : ℂ) ^ (n - 1) - a‖ ≤ D * Real.sqrt q⁻¹ := by
  have hne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [div_sub' (pow_ne_zero (n - 1) hne), norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hq.le, div_le_iff₀ (pow_pos hq _)]
  rw [mul_comm ((q : ℂ) ^ (n - 1)) a, mul_right_comm D]
  exact hB

theorem branch_coefficient_eq {q : ℝ} (hn : 1 ≤ n) (L B : ℂ) :
    L * (1 - ((q⁻¹ : ℝ) : ℂ)) * B / (q : ℂ) ^ n =
      L * (1 - ((q⁻¹ : ℝ) : ℂ)) * (q⁻¹ : ℝ) * (B / (q : ℂ) ^ (n - 1)) := by
  have he : (q : ℂ) ^ n = (q : ℂ) ^ (n - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he, Complex.ofReal_inv, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- The raw branch estimate implies an error of order q to the power -3/2. -/
theorem norm_raw_branch_coefficient (hq : 2 ≤ q) (hn : 1 ≤ n) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : ‖L - 1‖ ≤ C * q⁻¹) (ha : ‖a‖ ≤ 1)
    (hB : ‖B - a * (q : ℂ) ^ (n - 1)‖ ≤ D * q ^ (n - 1) * Real.sqrt q⁻¹) :
    ‖L * (1 - ((q⁻¹ : ℝ) : ℂ)) * B / (q : ℂ) ^ n - a / (q : ℂ)‖ ≤
      (C + 1) * (D + 1) * q ^ (-(1 + (1 / 2 : ℝ))) := by
  have hq' : 1 ≤ q := by linarith
  have hpos := zero_lt_one.trans_le hq'
  rw [branch_coefficient_eq hn, div_eq_mul_inv a, ← Complex.ofReal_inv,
    ← inv_mul_sqrt_inv_eq_rpow hpos]
  exact norm_branch_coefficient (inv_nonneg.mpr hpos.le) (inv_le_one_of_one_le₀ hq')
    hC hD hL ha (normalize_branch_sum hpos hB)

end Manin
