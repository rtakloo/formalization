import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Provisional A147. arXiv:2612.37749v1, §32 lines 7420–7429, 7520–7529
and 7542–7545. The application must identify `X` with the restricted output
average and `I` with the integral of the smooth test. It must supply the
comparison on the frame and the discard bound, the admissible residue law
estimate and the smooth Hecke estimate for the same smooth test on the recorded
frame. The constant `C` must bound the integral and the corresponding error
constants uniformly.
-/

namespace Manin

open Real

/-- The combined numerical input for the smooth comparison. Here `m` counts
blocks, `e` represents the pointwise error, `L` stands for `log B` and `δ`
for the paper's `δ'`. -/
def UnitaryLastSmoothInput (X I e : ℝ) (m : ℕ) (c C δ L Q T dmax : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    X ≤ exp (m * t) * (1 + 2 * Q ^ (-1 / 4 : ℝ)) *
      (I + C * exp (c * dmax) * Q ^ (-1 / 16 : ℝ)) + e +
      C * (L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + log (2 * Q) / (T * t * min t 1))

/-- The cube-root choice in §32 gives an explicit error bound. The positive
block count ensures that the smallness condition puts the refinement parameter
in the quadratic range. The signs of `c`, `δ`, `dmax` and `e` record the source
range and are unnecessary for the numerical deduction. -/
theorem unitary_last_smooth_comparison {X I e : ℝ} {m : ℕ} {c C δ L Q T dmax : ℝ}
    (hm : 0 < m) (_hc : 0 ≤ c) (hC : 0 ≤ C) (_hδ : 0 < δ) (hL : 1 ≤ L)
    (hQ : 2 ≤ Q) (hT : 0 < T) (_hmax : 0 ≤ dmax) (hscale : 32 * c * dmax ≤ log Q)
    (hI : 0 ≤ I) (hIC : I ≤ C) (_he : 0 ≤ e)
    (hsmall : (m : ℝ) * (log (2 * Q) / T) ^ (1 / 3 : ℝ) ≤ 1 / 2)
    (hinput : UnitaryLastSmoothInput X I e m c C δ L Q T dmax) :
    let u := (log (2 * Q) / T) ^ (1 / 3 : ℝ)
    X ≤ I + e + C * (6 * m + 8) *
      (u + L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + Q ^ (-1 / 32 : ℝ)) := by
  intro u
  have hQ' : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ'
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 < log (2 * Q) := log_pos (by linarith)
  have hu : 0 < u := by unfold u; positivity
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmu : (m : ℝ) * u ≤ 1 / 2 := hsmall
  have hu1 : u ≤ 1 := by linarith [le_mul_of_one_le_left hu.le hm']
  have hcube : u ^ 3 = log (2 * Q) / T := by
    unfold u
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hcost : log (2 * Q) / (T * u * min u 1) = u := by
    rw [min_eq_left hu1, div_eq_iff (by positivity), ← (eq_div_iff hT.ne').mp hcube]
    ring
  let q := Q ^ (-1 / 32 : ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hQ' (by norm_num)
  have hquarter : Q ^ (-1 / 4 : ℝ) ≤ q :=
    rpow_le_rpow_of_exponent_le hQ' (by norm_num)
  have hhecke : exp (c * dmax) * Q ^ (-1 / 16 : ℝ) ≤ q := by
    unfold q
    rw [rpow_def_of_pos hQpos, rpow_def_of_pos hQpos, ← exp_add, exp_le_exp]
    linarith
  have hexp : exp (m * u) ≤ 1 + 2 * (m * u) := by
    have hprod : exp (m * u) * (1 - m * u) ≤ 1 := by
      calc
        _ ≤ exp (m * u) * exp (-(m * u)) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(m * u))]) (exp_pos _).le
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linarith only [hprod, mul_nonneg (sub_nonneg.mpr hmu)
      (sub_nonneg.mpr (show 1 ≤ exp (m * u) from one_le_exp (by positivity)))]
  have hfactor : exp (m * u) * (1 + 2 * Q ^ (-1 / 4 : ℝ)) ≤ 1 + 6 * (m * u) + 2 * q := by
    calc
      _ ≤ (1 + 2 * (m * u)) * (1 + 2 * q) :=
        mul_le_mul hexp (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hq1 (show 0 ≤ (m : ℝ) * u by positivity)]
  have hmain : exp (m * u) * (1 + 2 * Q ^ (-1 / 4 : ℝ)) *
      (I + C * exp (c * dmax) * Q ^ (-1 / 16 : ℝ)) ≤ I + C * (6 * (m * u) + 8 * q) := by
    calc
      _ ≤ (1 + 6 * (m * u) + 2 * q) * (I + C * q) := by
        rw [mul_assoc C]
        exact mul_le_mul hfactor (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhecke hC))
          (by positivity) (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hIC (show 0 ≤ 6 * (m * u) + 2 * q by positivity),
          mul_le_mul_of_nonneg_right (show 1 + 6 * (m * u) + 2 * q ≤ 6 by linarith)
            (show 0 ≤ C * q by positivity)]
  have hbound : 6 * (m * u) + 8 * q + (L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + u) ≤
      (6 * m + 8) * (u + L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + q) := by
    linarith only [hu, show 0 ≤ L ^ (-1 / 2 : ℝ) by positivity, show 0 ≤ Q ^ (-δ) by positivity,
      show 0 ≤ (m : ℝ) * (L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + q) by positivity]
  calc
    X ≤ _ := hinput u hu
    _ ≤ I + e + C * (6 * (m * u) + 8 * q + (L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + u)) := by
      rw [hcost]
      linarith only [hmain]
    _ ≤ _ := by
      rw [mul_assoc C]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound hC)

end Manin
