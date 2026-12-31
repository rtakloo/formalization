import Manin.UnitaryConjugate
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A09. A subgroup of the unit circle contained in a sufficiently
small neighborhood of the identity is trivial. -/

namespace Manin

theorem unitary_small_powers {z : ℂ} (hn : ‖z‖ = 1)
    (h : ∀ n : ℕ, ‖z ^ n - 1‖ < 1) : z = 1 := by
  by_contra he
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have grow (n : ℕ) : (3/2 : ℝ) ^ n * ‖z - 1‖ ≤ ‖z ^ (2 ^ n : ℕ) - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := parallelogram_law_with_norm ℂ (z ^ (2 ^ n : ℕ)) (1 : ℂ)
      rw [norm_pow, hn, one_pow, norm_one] at hp
      have hb : (3/2 : ℝ) ≤ ‖z ^ (2 ^ n : ℕ) + 1‖ := by
        nlinarith [norm_nonneg (z ^ (2 ^ n : ℕ) + 1),
          norm_nonneg (z ^ (2 ^ n : ℕ) - 1), h (2 ^ n)]
      rw [pow_succ, mul_right_comm, pow_succ, pow_mul,
        show ∀ w : ℂ, w ^ 2 - 1 = (w - 1) * (w + 1) from fun w => by ring, norm_mul]
      exact mul_le_mul ih hb (by norm_num) (norm_nonneg _)
  obtain ⟨n, hN⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖) (show (1 : ℝ) < 3/2 by norm_num)
  exact not_le.mpr (h (2 ^ n)) (((div_lt_iff₀ hd).mp hN).le.trans (grow n))

end Manin
