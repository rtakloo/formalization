import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Analytic normalization for (3) and (5) of arXiv:2612.37749v1.
The application uses positive Picard rank. No assertion about rank zero is intended. -/

namespace Manin

open Filter Topology Asymptotics

/-- The denominator in (5), interpreted for rank at least one. -/
noncomputable def scale (b : ℕ) (B : ℝ) : ℝ := B * Real.log B ^ (b - 1)

theorem scale_pos (b : ℕ) {B : ℝ} (hB : 1 < B) : 0 < scale b B :=
  mul_pos (zero_lt_one.trans hB) (pow_pos (Real.log_pos hB) _)

/-- A normalized limit yields (3) provided the leading coefficient is positive. -/
theorem asymptotic_of_normalized {N : ℝ → ℝ} {b : ℕ} {c : ℝ}
    (hc : 0 < c) (h : Tendsto (fun B => N B / scale b B) atTop (𝓝 c)) :
    N ~[atTop] (fun B => c * scale b B) := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have hdiv := h.div_const c
    rw [div_self hc.ne'] at hdiv
    change Tendsto (fun B => N B / (c * scale b B)) atTop (𝓝 1)
    simpa only [div_div_eq_mul_div, div_mul_eq_div_div_swap] using hdiv
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    exact (mul_pos hc (scale_pos b hB)).ne'

end Manin
