import Manin.UnitaryPrimeWindow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Manin
open MeasureTheory Real Filter Topology Set
open scoped Classical

variable {P : Set ℕ} {δ : ℝ}

private theorem count_mono (P : Set ℕ) : Monotone (unitaryCount P) := by
  intro a b hab
  unfold unitaryCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hab) hn,hp⟩

private theorem tail_majorant {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ => 1 / (t * (log t)^2)) (Ioi a) := by
  have ht : Tendsto (fun x : ℝ => -(log x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  refine integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ ht
  · intro t ht
    have h : 1 < t := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (ha.trans ht)
    have hp := log_pos h
    have h0 : 0 < t := by linarith
    convert ((Real.hasDerivAt_log h0.ne').inv hp.ne').neg using 1
    field_simp
  · intro t ht
    have h : 0 < t := lt_trans (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ha) ht
    positivity

theorem unitary_count_div_top (h : UnitaryPrimeEstimate P δ) :
    Tendsto (fun x : ℝ => unitaryCount P x / x) atTop (𝓝 0) := by
  obtain ⟨C, hc, he⟩ := h
  have ht : Tendsto (fun x : ℝ => (log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_atTop
  have hu : Tendsto (fun x : ℝ => C * ((log x)⁻¹)^2) atTop (𝓝 0) := by
    simpa using (ht.pow 2).const_mul C
  have hd : Tendsto (fun x : ℝ => unitaryCount P x / x - δ * (log x)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hu
    filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with x hx hx'
    have hp : 0 < x := by linarith
    have hl := log_pos hx'
    rw [Real.norm_eq_abs, show unitaryCount P x / x - δ * (log x)⁻¹ =
      (unitaryCount P x - δ * (x / log x)) / x by field_simp; ring, abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right hx hp.le).trans (le_of_eq (by field_simp; ring))
  simpa using hd.add (ht.const_mul δ)

theorem unitary_error_limit (h : UnitaryPrimeEstimate P δ) :
    ∃ C : ℝ, Tendsto (fun x : ℝ =>
      ∫ t in Ioc (2 : ℝ) x, (unitaryCount P t - δ * (t / log t)) / t ^ 2) atTop (𝓝 C) := by
  obtain ⟨C, hc, he⟩ := h
  obtain ⟨a, ha⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop (2 : ℝ)))
  have h2 := (ha a le_rfl).2
  let f := fun t : ℝ => (unitaryCount P t - δ * (t / log t)) / t ^ 2
  have hi : IntegrableOn f (Ioi a) := by
    refine Integrable.mono' ((tail_majorant h2).const_mul C) ?_ ?_
    · have hm := (count_mono P).measurable
      unfold f
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨he',hp⟩ := ha t (le_of_lt ht)
      have hn : 0 < t := by linarith
      have hl := log_pos (show 1 < t by linarith)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hn 2)]
      exact (div_le_div_of_nonneg_right he' (sq_nonneg t)).trans (le_of_eq (by field_simp; ring))
  have hj : IntegrableOn f (Icc 2 a) := by
    have hz (x : ℝ) (hx : x ∈ Icc 2 a) : 1 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hl : ContinuousOn (fun x : ℝ => δ * (x / log x)) (Icc 2 a) := by
      intro x hx
      have hp := hz x hx
      exact (continuousAt_const.mul (continuousAt_id.div
        (Real.continuousAt_log (by linarith : x ≠ 0)) (log_pos hp).ne')).continuousWithinAt
    have hi' : IntegrableOn (unitaryCount P) (Icc 2 a) :=
      MonotoneOn.integrableOn_isCompact isCompact_Icc ((count_mono P).monotoneOn _)
    unfold f
    simp only [div_eq_mul_inv] at hl ⊢
    refine IntegrableOn.mul_continuousOn (hi'.sub (hl.integrableOn_compact isCompact_Icc)) ?_ isCompact_Icc
    exact (continuousOn_id.pow 2).inv₀ fun x hx =>
      pow_ne_zero _ (show x ≠ 0 by have := hz x hx; linarith)
  have H : IntegrableOn f (Ioi 2) :=
    ((hj.mono_set Ioc_subset_Icc_self).union hi).mono_set Ioi_subset_Ioc_union_Ioi
  refine ⟨_, (intervalIntegral_tendsto_integral_Ioi 2 H tendsto_id).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact intervalIntegral.integral_of_le hx

end Manin
