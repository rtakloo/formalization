import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Order.Filter.AtTopBot.Field

/-! Theorem 10.1. A fixed enlargement of the height ball multiplies
the big-bundle normalization by the corresponding power of the dilation. -/
namespace Manin
open Filter Topology

noncomputable def bigScale (a : ℝ) (b : ℕ) (B : ℝ) : ℝ :=
  B ^ a * Real.log B ^ (b-1)

theorem big_scale_pos (a : ℝ) (b : ℕ) {B : ℝ} (hb : 1 < B) : 0 < bigScale a b B :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) a) (pow_pos (Real.log_pos hb) _)

theorem big_scale_mul (a : ℝ) (b : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun B : ℝ => bigScale a b (c*B) / bigScale a b B) atTop (𝓝 (c ^ a)) := by
  have hlog : Tendsto (fun B : ℝ => Real.log (c*B) / Real.log B) atTop (𝓝 1) := by
    have hz : Tendsto (fun B : ℝ => Real.log c / Real.log B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h := hz.add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    rw [Real.log_mul hc.ne' (zero_lt_one.trans hB).ne',add_div,div_self (Real.log_pos hB).ne']
  have h := (hlog.pow (b-1)).const_mul (c^a)
  rw [one_pow,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [bigScale,bigScale,mul_div_mul_comm,Real.mul_rpow hc.le hB.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hB a).ne',div_pow]

theorem big_volume_mul {a L c : ℝ} {b : ℕ} {V : ℝ → ℝ}
    (hc : 0 < c) (hV : Tendsto (fun B => V B / bigScale a b B) atTop (𝓝 L)) :
    Tendsto (fun B => V (c*B) / bigScale a b B) atTop (𝓝 (L * c^a)) := by
  have ht : Tendsto (fun B : ℝ => c*B) atTop atTop := tendsto_id.const_mul_atTop hc
  refine ((hV.comp ht).mul (big_scale_mul a b hc)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (1 : ℝ))] with B hB
  exact div_mul_div_cancel₀ (big_scale_pos a b hB).ne'

end Manin
