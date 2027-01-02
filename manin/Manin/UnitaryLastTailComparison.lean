import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Provisional A146. arXiv:2612.37749v1, §31 lines 7258–7264 and §32 lines
7413–7420, 7520–7540. The numerical comparison uses an explicit sufficient
scale bound in place of the asymptotic condition on the maximum depth.

The application must identify `X` with the joint mass of the strict tail on
`F` and supply the cutoff comparison for all positive refinement parameters.
The Hecke tail estimate must apply to the enlarged cutoff at twice the radius
`exp (-d)` on the admissible records. Its constant and those of the discard
and refinement errors must have a common uniform majorant `C`.
-/

namespace Manin

open Real

/-- The numerical input from cutoff removal, the enlarged cutoff estimate and
the two error bounds. Here `L` represents `log B` and `δ` the paper's `δ'`. -/
def UnitaryLastTailInput (X m a c C δ L Q T d dmax : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    X ≤ exp (m * t) * (1 + 2 * Q ^ (-1 / 4 : ℝ)) *
      (C * (exp (-a * d) + exp (c * dmax) * Q ^ (-1 / 16 : ℝ))) +
      C * (L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + log (2 * Q) / (T * t * min t 1))

/-- The depth bound of §32 with an explicit constant. The refinement parameter
is proportional to the depth, so its truncated quadratic cost grows at least
linearly throughout the range `1 ≤ d ≤ dmax`. The signs of `c` and `δ` record
the source range and are unnecessary for this numerical deduction. -/
theorem unitary_last_tail_comparison {X m a c C δ L Q T d dmax : ℝ}
    (hm : 0 < m) (ha : 0 < a) (_hc : 0 ≤ c) (hC : 0 ≤ C) (_hδ : 0 < δ)
    (hL : 1 ≤ L) (hQ : 2 ≤ Q) (hT : 0 < T) (hd : 1 ≤ d) (hmax : d ≤ dmax)
    (hscale : 16 * (c + a) * dmax ≤ log Q)
    (hinput : UnitaryLastTailInput X m a c C δ L Q T d dmax) :
    let k := a / (2 * m)
    X ≤ C * (1 + 12 / a + 1 / (k * min k 1)) *
      (L ^ (-1 / 2 : ℝ) + Q ^ (-δ) + (1 + log (2 * Q) / T) / d) := by
  intro k
  have hk : 0 < k := by unfold k; positivity
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hQ' : 0 < Q := by linarith
  have hfactor : 1 + 2 * Q ^ (-1 / 4 : ℝ) ≤ 3 := by
    linarith [rpow_le_one_of_one_le_of_nonpos (show 1 ≤ Q by linarith)
      (show (-1 / 4 : ℝ) ≤ 0 by norm_num)]
  have hhecke : exp (c * dmax) * Q ^ (-1 / 16 : ℝ) ≤ exp (-a * d) := by
    rw [rpow_def_of_pos hQ', ← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hmax ha.le]
  have hexponent : m * (k * d) + -a * d = -(a * d / 2) := by
    unfold k
    field_simp
    ring
  have hdecay : exp (m * (k * d)) * exp (-a * d) ≤ 2 / (a * d) := by
    rw [← exp_add, hexponent, exp_neg, inv_eq_one_div]
    calc
      _ ≤ 1 / (a * d / 2) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        linarith [add_one_le_exp (a * d / 2)]
      _ = 2 / (a * d) := by ring
  have hmain : exp (m * (k * d)) * (1 + 2 * Q ^ (-1 / 4 : ℝ)) *
      (C * (exp (-a * d) + exp (c * dmax) * Q ^ (-1 / 16 : ℝ))) ≤
      C * (12 / a * (1 / d)) := by
    calc
      _ ≤ exp (m * (k * d)) * 3 * (C * (exp (-a * d) + exp (-a * d))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfactor (exp_pos _).le)
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hhecke) hC) (by positivity)
          (by positivity)
      _ = 6 * C * (exp (m * (k * d)) * exp (-a * d)) := by ring
      _ ≤ 6 * C * (2 / (a * d)) := mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = _ := by ring
  have hmin : 0 < min k 1 := lt_min hk zero_lt_one
  have hden : k * min k 1 * d ≤ k * d * min (k * d) 1 := by
    rw [mul_right_comm k]
    exact mul_le_mul_of_nonneg_left
      (min_le_min (le_mul_of_one_le_right hk.le hd) le_rfl) (by positivity)
  have hlog : 0 ≤ log (2 * Q) := log_nonneg (by nlinarith)
  have herr : log (2 * Q) / (T * (k * d) * min (k * d) 1) ≤
      1 / (k * min k 1) * (log (2 * Q) / T / d) := by
    calc
      _ ≤ log (2 * Q) / (T * (k * min k 1 * d)) :=
        div_le_div_of_nonneg_left hlog (by positivity)
          (by rw [mul_assoc T]; exact mul_le_mul_of_nonneg_left hden hT.le)
      _ = _ := by ring
  let S := L ^ (-1 / 2 : ℝ) + Q ^ (-δ)
  let R := S + (1 + log (2 * Q) / T) / d
  have hS : 0 ≤ S := by
    have hL' : 0 < L := zero_lt_one.trans_le hL
    unfold S
    positivity
  have hSR : S ≤ R := le_add_of_nonneg_right (by positivity)
  have hdepth : 1 / d ≤ R := by
    apply le_add_of_nonneg_of_le hS
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd'.le
  have hcost : log (2 * Q) / T / d ≤ R := by
    apply le_add_of_nonneg_of_le hS
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd'.le
  calc
    X ≤ _ := hinput (k * d) (by positivity)
    _ ≤ C * (12 / a * R) + C * (R + 1 / (k * min k 1) * R) :=
      add_le_add (hmain.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdepth (by positivity)) hC))
        (mul_le_mul_of_nonneg_left (add_le_add hSR
          (herr.trans (mul_le_mul_of_nonneg_left hcost (by positivity)))) hC)
    _ = _ := by
      change _ = C * (1 + 12 / a + 1 / (k * min k 1)) * R
      ring

end Manin
