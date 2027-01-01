import Manin.ReferenceTail
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! A uniform lower bound for arbitrary finite products of positive reference masses.
The summable deviation from one controls the absolute logarithmic sum, so the
bound is independent of the finite set. -/

namespace Manin

open Finset

theorem reference_finite_product_lower {a : ℕ → ℝ}
    (hp : ∀ k, 0 < a k) (hs : Summable fun k => ‖a k - 1‖)
    (s : Finset ℕ) :
    Real.exp (-(∑' k, ‖Real.log (a k)‖)) ≤ ∏ k ∈ s, a k := by
  have hlogs : Summable fun k => Real.log (a k) := reference_log_summable hs
  have hnorm : Summable fun k => ‖Real.log (a k)‖ := hlogs.norm
  have hsum : (∑ k ∈ s, ‖Real.log (a k)‖) ≤ ∑' k, ‖Real.log (a k)‖ :=
    hnorm.sum_le_tsum s (fun k _ => norm_nonneg _)
  have hbelow : -(∑' k, ‖Real.log (a k)‖) ≤ ∑ k ∈ s, Real.log (a k) := by
    calc
      -(∑' k, ‖Real.log (a k)‖) ≤ -(∑ k ∈ s, ‖Real.log (a k)‖) := neg_le_neg hsum
      _ = ∑ k ∈ s, -‖Real.log (a k)‖ := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ k ∈ s, Real.log (a k) := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [Real.norm_eq_abs] using neg_abs_le (Real.log (a k))
  calc
    Real.exp (-(∑' k, ‖Real.log (a k)‖)) ≤
        Real.exp (∑ k ∈ s, Real.log (a k)) := Real.exp_le_exp.mpr hbelow
    _ = ∏ k ∈ s, a k := by
      rw [Real.exp_sum]
      simp_rw [Real.exp_log (hp _)]

end Manin
