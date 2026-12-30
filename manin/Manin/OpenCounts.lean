import Manin.BranchEstimate

/-! §3, Lemma 3.2, Steps 3 and 4. Transfer a projective point estimate
to an open subset by accounting for the points removed. The projective
estimate and the size bound on the deleted locus are explicit inputs. -/

namespace Manin

/-- The point count of projective space, evaluated at a real parameter. -/
noncomputable def projectivePoints (q : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), q ^ i

variable {q A B C : ℝ} {d : ℕ}

/-- A dimension-independent estimate, including the empty tail in dimension zero. -/
theorem projectivePoints_tail (hq : 2 ≤ q) (d : ℕ) :
    0 ≤ projectivePoints q d - q ^ d ∧
      projectivePoints q d - q ^ d ≤ 2 * (q ^ d / q) := by
  have hp : 0 < q := by linarith
  have ht (m : ℕ) : projectivePoints q m - q ^ m = ∑ i ∈ Finset.range m, q ^ i := by
    rw [projectivePoints, Finset.sum_range_succ, add_sub_cancel_right]
  rw [ht]
  refine ⟨Finset.sum_nonneg (fun i _ => (pow_pos hp i).le), ?_⟩
  induction d with
  | zero =>
    rw [Finset.sum_range_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (pow_pos hp _).le hp.le)
  | succ d ih =>
    have hhalf : 2 * (q ^ d / q) ≤ q ^ d := by
      rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hq (pow_pos hp _).le
    rw [Finset.sum_range_succ, pow_succ, mul_div_cancel_right₀ _ hp.ne', two_mul]
    exact add_le_add_right (ih.trans hhalf) _

/-- Removing a lower-dimensional locus preserves the square-root error.
The coefficients are independent of the dimension and field size. -/
theorem abs_open_count_error {N deleted : ℝ} (hq : 2 ≤ q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hN : |N - projectivePoints q d| ≤ B * q ^ d * Real.sqrt q⁻¹ + C * (q ^ d / q))
    (hdel₀ : 0 ≤ deleted) (hdel : deleted ≤ A * (projectivePoints q d - q ^ d)) :
    |(N - deleted) - q ^ d| ≤ (B + 2 * C + 2 * A + 2) * q ^ d * Real.sqrt q⁻¹ := by
  obtain ⟨hl, hu⟩ := projectivePoints_tail hq d
  have hp : 0 < q := by linarith
  have hi : 0 ≤ q⁻¹ := inv_nonneg.mpr hp.le
  have hi' : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs : q⁻¹ ≤ Real.sqrt q⁻¹ :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hi hi')
  have ht : q ^ d / q ≤ q ^ d * Real.sqrt q⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hs (pow_pos hp _).le
  have hd := hdel.trans (mul_le_mul_of_nonneg_left hu hA)
  have ha := mul_le_mul_of_nonneg_left ht hA
  have hc := mul_le_mul_of_nonneg_left ht hC
  have hc' := mul_nonneg hC (div_nonneg (pow_pos hp d).le hp.le)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hN
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, hl, hu, ht, hd, ha, hc, hc', hdel₀]

/-- The corresponding bound for the complex-valued count of the open subset. -/
theorem norm_open_count_error {N deleted : ℕ} (hq : 2 ≤ q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hN : |(N : ℝ) - projectivePoints q d| ≤ B * q ^ d * Real.sqrt q⁻¹ + C * (q ^ d / q))
    (hsub : deleted ≤ N) (hdel : (deleted : ℝ) ≤ A * (projectivePoints q d - q ^ d)) :
    ‖((N - deleted : ℕ) : ℂ) - (q : ℂ) ^ d‖ ≤
      (B + 2 * C + 2 * A + 2) * q ^ d * Real.sqrt q⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Nat.cast_sub hsub]
  exact abs_open_count_error hq hA hC hN (Nat.cast_nonneg _) hdel

end Manin
