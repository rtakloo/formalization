import Mathlib

/-! The numerical telescope in the proof of Proposition 30.2.
The refinement/relabeling argument supplies `haverage`; this file only
uses the endpoint bounds on the excess functional. -/

namespace Manin

open Finset

/-- Averaging `T` successive refinement increments costs one factor of `T`.
In the intended application `E a` is the excess at the partition with
the first `a` auxiliary lists minus the excess at the initial partition.
Thus `E 0 = 0`; the endpoint bound does not hold for unshifted excess. -/
theorem entropy_excess_telescope (T : ℕ) (hT : 0 < T) (E : ℕ → ℝ)
    (M A : ℝ) (hzero : 0 ≤ E 0) (hfinal : E T ≤ M)
    (haverage : A ≤ (∑ a ∈ range T, (E (a + 1) - E a)) / T) :
    A ≤ M / T := by
  rw [sum_range_sub] at haverage
  have hden : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  exact haverage.trans (div_le_div_of_nonneg_right (by linarith) hden.le)

/-- Conditional numerical bound for the shifted excess sequence in
Proposition 30.2, before summing over grid levels. The average-increment
premise still requires the actual auxiliary-list relabeling. -/
theorem entropy_excess_increment (T m : ℕ) (hT : 0 < T) (u A : ℝ)
    (E : ℕ → ℝ) (hzero : 0 ≤ E 0)
    (hfinal : E T ≤ min 1 ((m : ℝ) * u))
    (haverage : A ≤ (∑ a ∈ range T, (E (a + 1) - E a)) / T) :
    A ≤ min 1 ((m : ℝ) * u) / T :=
  entropy_excess_telescope T hT E _ A hzero hfinal haverage

end Manin
