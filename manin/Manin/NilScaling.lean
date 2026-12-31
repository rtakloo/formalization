import Manin.Specialization
import Mathlib.Order.Filter.AtTopBot.Field

/-! Section 6. Scaling of the counting denominator and control of the
thin multiplicative shell between two nearby height windows. -/

namespace Manin

open Filter Topology
open scoped Classical

/-- A fixed positive dilation multiplies the leading scale by its dilation factor. -/
theorem tendsto_scale_mul (b : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun B : ℝ => scale b (c * B) / scale b B) atTop (𝓝 c) := by
  have hlog : Tendsto (fun B : ℝ => Real.log (c * B) / Real.log B) atTop (𝓝 1) := by
    have hz : Tendsto (fun B : ℝ => Real.log c / Real.log B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h := hz.add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    rw [Real.log_mul hc.ne' (zero_lt_one.trans hB).ne', add_div, div_self (Real.log_pos hB).ne']
  have h := (hlog.pow (b - 1)).const_mul c
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [scale, scale, mul_div_mul_comm, mul_div_cancel_right₀ c hB.ne', div_pow]

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [TopologicalSpace A] [TopologicalSpace V] [SMul ℝ V] {D : CountingData P A V}

/-- Count at height cB while retaining the denominator at B. -/
theorem normalizedCount_mul_of_formula5 (h5 : Formula5 D) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun B : ℝ => ((D.window (c * B)).card : ℝ) / scale D.b B)
      atTop (𝓝 (D.alpha * D.beta * D.tau * c)) := by
  have ht : Tendsto (fun B : ℝ => c * B) atTop atTop := tendsto_id.const_mul_atTop hc
  refine (((normalizedCount_of_formula5 h5).comp ht).mul (tendsto_scale_mul D.b hc)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (1 : ℝ))] with B hB
  exact div_mul_div_cancel₀ (scale_pos D.b hB).ne'

/-- The signed difference is valid for either sign of the logarithmic width. -/
theorem normalizedShell_of_formula5 (h5 : Formula5 D) (δ : ℝ) :
    Tendsto (fun B : ℝ =>
      (((D.window (Real.exp δ * B)).card : ℝ) - (D.window (Real.exp (-δ) * B)).card) /
        scale D.b B) atTop
      (𝓝 (D.alpha * D.beta * D.tau * (Real.exp δ - Real.exp (-δ)))) := by
  simpa only [sub_div, mul_sub] using
    (normalizedCount_mul_of_formula5 h5 (Real.exp_pos δ)).sub
      (normalizedCount_mul_of_formula5 h5 (Real.exp_pos (-δ)))

/-- For nonnegative width the shell includes its upper boundary and omits its lower one. -/
theorem normalizedShell_card_of_formula5 (h5 : Formula5 D) {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun B : ℝ =>
      (((D.window (Real.exp δ * B) \ D.window (Real.exp (-δ) * B)).card : ℝ) /
        scale D.b B)) atTop
      (𝓝 (D.alpha * D.beta * D.tau * (Real.exp δ - Real.exp (-δ)))) := by
  refine (normalizedShell_of_formula5 h5 δ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
  have hsub : D.window (Real.exp (-δ) * B) ⊆ D.window (Real.exp δ * B) := by
    intro x hx
    rw [D.mem_window] at hx ⊢
    exact hx.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((neg_nonpos.mpr hδ).trans hδ)) hB)
  rw [Finset.card_sdiff hsub, Nat.cast_sub (Finset.card_le_card hsub)]

/-- A fixed positive width can make the eventual normalized shell count
arbitrarily small, including when the leading coefficient vanishes. -/
theorem exists_small_shell_of_formula5 (h5 : Formula5 D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ B : ℝ in atTop,
      ((D.window (Real.exp δ * B) \ D.window (Real.exp (-δ) * B)).card : ℝ) /
        scale D.b B < ε := by
  have hc : Continuous (fun δ : ℝ =>
      D.alpha * D.beta * D.tau * (Real.exp δ - Real.exp (-δ))) :=
    continuous_const.mul (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg))
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      D.alpha * D.beta * D.tau * (Real.exp δ - Real.exp (-δ)) < ε :=
    ((hc.tendsto 0).eventually (gt_mem_nhds (by simp [hε]))).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hd⟩ := (hs.and he).exists
  refine ⟨δ, hδ, ?_⟩
  exact (normalizedShell_card_of_formula5 h5 (le_of_lt hδ)).eventually (gt_mem_nhds hd)

end Manin
