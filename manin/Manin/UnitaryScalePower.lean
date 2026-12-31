import Manin.UnitaryScaleCost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §32–33. Uniform lower bounds on the last scale and power savings
at every round through the final round. L denotes log B. -/

namespace Manin
open Real Filter Topology

noncomputable def unitaryScaleBeta (N : ℕ) : ℝ :=
  1 / (1000 * ((N : ℝ) + 1)^2)

theorem unitary_scale_beta (N : ℕ) : unitaryScaleBeta N = 2 * unitaryBlockWidth N := by
  unfold unitaryScaleBeta unitaryBlockWidth
  field_simp
  ring

theorem unitary_scale_power (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ s Q : ℝ, 0 ≤ s → s ≤ (1 - unitaryScaleBeta N) * log L →
      UnitaryFullScale N 0 L s Q →
      exp (L ^ unitaryBlockWidth N) ≤ Q ∧ log L ≤ 2 * (L * exp (-s)) := by
  have hg := unitary_gamma_pos N
  filter_upwards [(isLittleO_log_rpow_atTop hg).bound zero_lt_one,
    eventually_gt_atTop (1 : ℝ)] with L hl hL
  intro s Q hs hf hq
  have hL' := zero_lt_one.trans hL
  have hlog := log_pos hL
  rw [one_mul, Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at hl
  rw [unitary_scale_beta] at hf
  have hd : L ^ unitaryBlockWidth N ≤ L * exp (-s) := by
    rw [rpow_def_of_pos hL']
    calc
      _ ≤ exp (log L + -s) := exp_le_exp.mpr (by nlinarith [mul_pos hg hlog])
      _ = _ := by rw [exp_add, exp_log hL']
  have hlo := (unitary_scale_bounds hL' hs hq).1
  rw [(unitary_last_block N).1] at hlo
  have hpos : 0 < Q := by obtain ⟨i, _, _, rfl, _⟩ := hq; positivity
  refine ⟨(le_log_iff_exp_le hpos).mp (hd.trans (le_trans ?_ hlo)), ?_⟩
  · exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
  · linarith

theorem unitary_scale_depth (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ L Q : ℝ, 0 < L → UnitaryFullScale N 0 L s Q →
      2 * (L * exp (-s)) < ε * log Q := by
  have ht : Tendsto (fun s : ℝ => exp (unitaryBlockWidth N * s)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (unitary_gamma_pos N))
  filter_upwards [ht.eventually (eventually_gt_atTop (2/ε)), eventually_ge_atTop (0 : ℝ)]
    with s h hs
  intro L Q hL hq
  have hlo := (unitary_scale_bounds hL hs hq).1
  rw [(unitary_last_block N).1] at hlo
  have ht' := mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp h) (mul_pos hL (exp_pos (-s)))
  linarith only [ht', mul_le_mul_of_nonneg_left hlo he.le]

theorem unitary_scale_decay (N : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ s Q : ℝ, 0 ≤ s → s ≤ (1 - unitaryScaleBeta N) * log L →
      UnitaryFullScale N 0 L s Q → Q ^ (-δ) ≤ ε * L ^ (-(1/2 : ℝ)) := by
  filter_upwards [unitary_scale_power N,
    (isLittleO_log_rpow_atTop (unitary_gamma_pos N)).bound hd,
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually (gt_mem_nhds he),
    eventually_gt_atTop (1 : ℝ)] with L hp hl ht hL
  intro s Q hs hf hq
  have hL' := zero_lt_one.trans hL
  rw [Real.norm_of_nonneg (log_pos hL).le, Real.norm_of_nonneg (by positivity)] at hl
  have hQ := (exp_pos _).trans_le (hp s Q hs hf hq).1
  have h1 := (le_log_iff_exp_le hQ).mpr (hp s Q hs hf hq).1
  calc
    _ ≤ exp (-log L) := by
      rw [rpow_def_of_pos hQ, exp_le_exp]
      linarith only [hl, mul_le_mul_of_nonneg_left h1 hd.le]
    _ = L ^ (-(1/2 : ℝ)) * L ^ (-(1/2 : ℝ)) := by
      rw [exp_neg, exp_log hL', ← rpow_add hL', show -(1/2 : ℝ) + -(1/2) = -1 by norm_num,
        rpow_neg_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht.le (by positivity)

end Manin
