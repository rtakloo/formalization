import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §29, v1 lines 6817–6828. A numerical sufficient condition for the
strict support threshold in the triple-convolution estimate. This concerns
only finite-group cardinality bounds; it does not assert the geometric
reduction or the Lie-layer lifting in the paper. -/

namespace Manin

open Real

/-- The quantitative support threshold. The cardinalities of `G`, `H`,
and the largest coset part `A` are represented by positive real numbers.
The bound on `A` is the exact consequence of a reduction set of size at
least `q^(n−1/6)` spread across at most `M` cosets. -/
theorem unitary_dyadic_support_rate
    {q C M n g h a : ℝ} (hq : 2 ≤ q) (hC : 0 < C) (hM : 0 < M)
    (hg : 0 < g) (hh : 0 < h) (ha : 0 < a)
    (hG : g ≤ C * q ^ n) (hH : h ≤ g)
    (hA : q ^ (n - 1 / 6) ≤ M * a)
    (hlarge : 16 * (C * M) ^ (6 : ℕ) < q) :
    √(2 * g / (q - 1)) * a ^ (-(3 / 2 : ℝ)) < 1 / h := by
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q - 1 := by linarith
  have hz : 0 < q ^ n := Real.rpow_pos_of_pos hq0 _
  have hr : 0 < q ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hp : 0 < a ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
  have heq : q ^ n = q ^ (n - 1 / 6) * q ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  have hr3 : (q ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = √q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hza : q ^ n ≤ M * a * q ^ (1 / 6 : ℝ) := by
    rw [heq]
    exact mul_le_mul_of_nonneg_right hA hr.le
  have hbound : g ≤ C * M * a * q ^ (1 / 6 : ℝ) := by
    calc
      g ≤ C * q ^ n := hG
      _ ≤ C * (M * a * q ^ (1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left hza hC.le
      _ = C * M * a * q ^ (1 / 6 : ℝ) := by ring
  have hlarge' : 4 * (C * M) ^ (3 : ℕ) < √q := by
    have hroot : (√q) ^ (2 : ℕ) = q := Real.sq_sqrt hq0.le
    have hp0 : 0 ≤ C * M := (mul_pos hC hM).le
    nlinarith [sq_nonneg (4 * (C * M) ^ (3 : ℕ) - √q)]
  have hqbound : 2 * (C * M) ^ (3 : ℕ) * √q < q - 1 := by
    have hroot : (√q) ^ (2 : ℕ) = q := Real.sq_sqrt hq0.le
    have hle : q / 2 ≤ q - 1 := by linarith
    nlinarith [mul_pos (pow_pos (mul_pos hC hM) 3) hs]
  have hnum : 2 * g * h ^ (2 : ℕ) < (q - 1) * a ^ (3 : ℕ) := by
    have hpow : g ^ (3 : ℕ) ≤ (C * M) ^ (3 : ℕ) * a ^ (3 : ℕ) * √q := by
      calc
        g ^ (3 : ℕ) ≤ (C * M * a * q ^ (1 / 6 : ℝ)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ hg.le hbound 3
        _ = (C * M) ^ (3 : ℕ) * a ^ (3 : ℕ) * √q := by
          rw [mul_pow, mul_pow, hr3]
    have hgh : g * h ^ (2 : ℕ) ≤ g ^ (3 : ℕ) := by
      have hh2 : h ^ (2 : ℕ) ≤ g ^ (2 : ℕ) := pow_le_pow_left₀ hh.le hH 2
      nlinarith [mul_le_mul_of_nonneg_left hh2 hg.le]
    have ha3 : 0 < a ^ (3 : ℕ) := pow_pos ha _
    nlinarith [mul_lt_mul_of_pos_right hqbound ha3]
  have hsqrt : 0 ≤ √(2 * g / (q - 1)) := Real.sqrt_nonneg _
  have hsq : (√(2 * g / (q - 1))) ^ (2 : ℕ) = 2 * g / (q - 1) := by
    rw [Real.sq_sqrt]
    positivity
  have hp2 : (a ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = a ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    exact Real.rpow_natCast a 3
  rw [Real.rpow_neg ha.le]
  have hmain : √(2 * g / (q - 1)) * h < a ^ (3 / 2 : ℝ) := by
    apply (sq_lt_sq₀ (mul_nonneg hsqrt hh.le) hp.le).mp
    rw [mul_pow, hsq, hp2]
    calc
      2 * g / (q - 1) * h ^ (2 : ℕ) = (2 * g * h ^ (2 : ℕ)) / (q - 1) := by ring
      _ < a ^ (3 : ℕ) := (div_lt_iff₀ hqm).2 (by nlinarith [hnum])
  apply (lt_div_iff₀ hh).2
  calc
    √(2 * g / (q - 1)) * (a ^ (3 / 2 : ℝ))⁻¹ * h =
        (√(2 * g / (q - 1)) * h) / a ^ (3 / 2 : ℝ) := by ring
    _ < 1 := (div_lt_iff₀ hp).2 (by simpa using hmain)

end Manin
