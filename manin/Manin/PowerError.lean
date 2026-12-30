import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Lemma 3.3, Step 1. Normalize a power-saving estimate for a
fixed modulus and field. A bounded error suffices in degree one. -/

namespace Manin

open Filter Topology

theorem tendsto_count_of_power_saving {A : ℝ → ℝ} {c C δ : ℝ} (hd : 0 < δ)
    (h : ∀ X : ℝ, 1 ≤ X → |A X - c * X| ≤ C * X ^ (1 - δ)) :
    Tendsto (fun X => A X / X) atTop (𝓝 c) := by
  have hl := (tendsto_rpow_neg_atTop hd).const_mul C
  rw [mul_zero] at hl
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl.eventually (gt_mem_nhds he)] with X hx hX
  have hp := zero_lt_one.trans_le hx
  rw [Real.dist_eq, div_sub' hp.ne', mul_comm X c, abs_div, abs_of_pos hp]
  apply lt_of_le_of_lt _ hX
  rw [div_le_iff₀ hp, mul_assoc, ← Real.rpow_add_one hp.ne', neg_add_eq_sub]
  exact h X hx

end Manin
