import Manin.ShellCharacter
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Complex.BigOperators

/-! Proposition 9.2, Step 4. The complete second moment of a geometric
sum is exact for a frequency interval of length at most p. -/

namespace Manin

open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- Distinct frequencies below p give a nonzero slope in the complete
residue sum, irrespective of the common complex rotation. -/
theorem relative_moment_off_diagonal (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 0)
    (z : ℂ) {i j : ℕ} (hi : i < p) (hj : j < p) (hne : i ≠ j) :
    (∑ b : ZMod p, (z * ψ b)^i * conj ((z * ψ b)^j)) = 0 := by
  have ha : (i : ZMod p) - j ≠ 0 := by
    intro h
    have he := congrArg ZMod.val (sub_eq_zero.mp h)
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at he
    exact hne he
  have hc (b : ZMod p) :
      ψ b ^ i * conj (ψ b ^ j) = ψ (((i : ZMod p) - j) * b) := by
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    simp only [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hs : (∑ b : ZMod p, ψ (((i : ZMod p) - j) * b)) = 0 := by
    simpa only [zero_add] using sum_shell_affine hψ ha 0
  calc
    _ = z ^ i * conj (z ^ j) * ∑ b : ZMod p, ψ (((i : ZMod p) - j) * b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_pow, mul_pow, map_mul, mul_mul_mul_comm, hc]
    _ = 0 := by rw [hs, mul_zero]

theorem relative_moment (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 0)
    (hunit : ∀ b, ‖ψ b‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) (hN : N ≤ p) :
    (∑ b : ZMod p, ‖∑ i ∈ Finset.range N, (z * ψ b)^i‖ ^ 2) = (p : ℝ) * N := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ Finset.range N, (p : ℂ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i hi]
      · simp only [Complex.mul_conj', norm_pow, norm_mul, hz, hunit, one_mul, one_pow,
          Complex.ofReal_one]
        simp [ZMod.card]
      · intro j hj hji
        exact relative_moment_off_diagonal ψ hψ z
          ((Finset.mem_range.mp hi).trans_le hN) ((Finset.mem_range.mp hj).trans_le hN) hji.symm
    _ = _ := by simp [mul_comm]

end Manin
