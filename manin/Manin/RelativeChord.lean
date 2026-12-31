import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposition 9.2. The geometric sum controls the length of a progression
up to an error measured by the squared chord from the phase to one. -/

namespace Manin

theorem relative_chord (w : ℂ) (hw : ‖w‖ = 1) (N : ℕ) :
    (N : ℝ) ^ 2 ≤ 2 * ‖∑ i ∈ Finset.range N, w ^ i‖ ^ 2 +
      4 * (N : ℝ) ^ 4 * (1 - w.re) := by
  have hgeom (i : ℕ) : ‖∑ j ∈ Finset.range i, w ^ j‖ ≤ (i : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_pow, hw]
  have hpow (i : ℕ) (hi : i ∈ Finset.range N) :
      ‖w ^ i - 1‖ ≤ (N : ℝ) * ‖w - 1‖ := by
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hgeom i).trans (Nat.cast_le.mpr (Finset.mem_range.mp hi).le)) (norm_nonneg _)
  have hsum : ‖∑ i ∈ Finset.range N, (w ^ i - 1)‖ ≤ (N : ℝ) ^ 2 * ‖w - 1‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpow).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, sq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hsum
  have htri : (N : ℝ) ≤ ‖∑ i ∈ Finset.range N, w ^ i‖ + (N : ℝ) ^ 2 * ‖w - 1‖ := by
    have h := norm_sub_norm_le (N : ℂ) (∑ i ∈ Finset.range N, w ^ i)
    rw [Complex.norm_natCast, norm_sub_rev] at h
    exact sub_le_iff_le_add'.mp (h.trans hsum)
  have hch : ‖w - 1‖ ^ 2 = 2 * (1 - w.re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm w, hw,
      Complex.normSq_one, map_one, mul_one]
    ring
  have hsquare (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    linarith only [sq_nonneg (x - y)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg N) htri 2).trans ((hsquare _ _).trans_eq ?_)
  rw [mul_pow, hch]
  ring

end Manin
