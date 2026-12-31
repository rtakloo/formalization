import Manin.UnitaryPrimeWindow

/-! §19. Counts on fixed-ratio half-open intervals, with a fixed finite
set removed from the completely split primes. -/

namespace Manin

open NumberField Filter Real Topology
open scoped Classical

theorem unitary_below_estimate {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |((unitaryPrimesBelow P x).card : ℝ) - δ * (x / log x)| ≤ C * (x / (log x)^2) := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [he, unitary_scale_top.eventually (eventually_ge_atTop 1)] with x hx ht
  obtain ⟨d, hd, _, hdj, hcard⟩ := unitary_boundary P x
  have hb : |((unitaryPrimesBelow P x).card : ℝ) - unitaryCount P x| ≤ 1 := by
    rw [unitaryCount, hcard, Finset.card_union_of_disjoint hdj, Nat.cast_add, abs_sub_comm,
      add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_le_card hd).trans_eq (Finset.card_singleton _)
  rw [add_mul, one_mul, add_comm (C * _)]
  exact (abs_sub_le _ (unitaryCount P x) _).trans (add_le_add (hb.trans ht) hx)

private theorem below_ratio {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ) :
    Tendsto (fun x : ℝ => ((unitaryPrimesBelow P x).card : ℝ) * log x / x) atTop (𝓝 δ) := by
  obtain ⟨C, _, he⟩ := unitary_below_estimate h
  have ht : Tendsto (fun x : ℝ => C / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with x hx h1
  have xp := zero_lt_one.trans h1
  have lp := log_pos h1
  rw [Real.dist_eq]
  calc
    _ = |((unitaryPrimesBelow P x).card : ℝ) - δ * (x / log x)| * (log x / x) := by
      rw [← abs_of_pos (div_pos lp xp), ← abs_mul]
      congr 1
      field_simp
      ring
    _ ≤ C * (x / (log x)^2) * (log x / x) :=
      mul_le_mul_of_nonneg_right hx (div_pos lp xp).le
    _ = C / log x := by field_simp; ring

private theorem scaled_below_ratio {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => ((unitaryPrimesBelow P (a * R)).card : ℝ) * log R / R)
      atTop (𝓝 (δ * a)) := by
  have ht : Tendsto (fun R : ℝ => a * R) atTop atTop := tendsto_id.const_mul_atTop ha
  have hl : Tendsto (fun R : ℝ => log a / log (a * R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp ht)
  have hr := (((below_ratio h).comp ht).mul_const a).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hl)
  rw [sub_zero, mul_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (eventually_gt_atTop 1)] with R hR h1
  have hp := log_pos h1
  have he : 1 - log a / log (a * R) = log R / log (a * R) := by
    field_simp
    rw [log_mul ha.ne' hR.ne']
    ring
  simp only [Function.comp_apply, he]
  field_simp
  ring

theorem unitary_window_ratio {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun R : ℝ => ((unitaryWindow P (a * R) (b * R)).card : ℝ) * Real.log R / R)
      atTop (𝓝 (δ * (b - a))) := by
  rw [mul_sub]
  refine ((scaled_below_ratio h (ha.trans hab)).sub (scaled_below_ratio h ha)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have ht := unitary_below_mono P (mul_le_mul_of_nonneg_right hab.le hR.le)
  have he : ((unitaryWindow P (a * R) (b * R)).card : ℝ) + (unitaryPrimesBelow P (a * R)).card =
      (unitaryPrimesBelow P (b * R)).card := by
    unfold unitaryWindow
    exact_mod_cast Finset.card_sdiff_add_card_eq_card ht
  rw [← he]
  ring

theorem unitary_split_window_ratio (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun R : ℝ => ((unitaryWindow (unitarySplit E \ (F : Set ℕ))
      (a * R) (b * R)).card : ℝ) * Real.log R / R)
      atTop (𝓝 ((Module.finrank ℚ E : ℝ)⁻¹ * (b - a))) :=
  unitary_window_ratio (unitary_exclude_estimate (unitary_split_estimate ht E) F) ha hab

end Manin
