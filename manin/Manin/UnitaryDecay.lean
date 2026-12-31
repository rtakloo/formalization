import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A29. For a fixed field, both error terms in the effective
Chebotarev estimate are eventually bounded by x / (log x)². -/

namespace Manin

open Filter Real Topology

theorem unitary_exceptional_decay (β : ℝ) (hb : β < 1) :
    ∀ᶠ x : ℝ in atTop, x ^ β ≤ x / (Real.log x) ^ 2 := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hb)).bound zero_lt_one
  filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx h
  have hx' : 0 < x := zero_lt_one.trans h
  have hl : 0 < log x := log_pos h
  rw [rpow_two, one_mul, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (rpow_nonneg hx'.le _)] at hx
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  calc
    _ ≤ x ^ β * x ^ (1 - β) := mul_le_mul_of_nonneg_left hx (rpow_nonneg hx'.le _)
    _ = x := by rw [← rpow_add hx', show β + (1 - β) = 1 by ring, rpow_one]

theorem unitary_cheb_decay (c n : ℝ) (hc : 0 < c) (hn : 0 < n) :
    ∀ᶠ x : ℝ in atTop, x * Real.exp (-c * Real.sqrt (Real.log x / n)) ≤
      x / (Real.log x) ^ 2 := by
  have ht : Tendsto (fun x => √(log x / n)) atTop atTop := by
    simp_rw [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp
      (tendsto_log_atTop.atTop_div_const hn)
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(4 : ℕ)) c hc).comp ht).const_mul
    (n ^ 2)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (1 : ℝ)]
    with x hx h
  have hl := log_pos h
  simp only [Function.comp_apply, rpow_natCast] at hx
  have eq : n ^ 2 * √(log x / n) ^ 4 = log x ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (div_nonneg hl.le hn.le)]
    field_simp
  rw [← mul_assoc, eq] at hx
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  calc
    _ = x * (log x ^ 2 * exp (-c * √(log x / n))) := by ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left hx.le (zero_lt_one.trans h).le
    _ = x := mul_one _

theorem unitary_scale_top :
    Tendsto (fun x : ℝ => x / (Real.log x) ^ 2) atTop atTop := by
  refine ((tendsto_exp_div_pow_atTop 2).comp tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, exp_log hx]

end Manin
