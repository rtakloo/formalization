import Manin.BigScale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Proposition 11.2. Rescale the radius in the smoothed limits using
the volume asymptotic of Proposition 11.1. Both errors tend to zero with
the logarithmic distortion parameter. -/

namespace Manin

open Filter Topology

variable {V W : ℝ → ℝ} {a L m : ℝ} {b : ℕ} (hL : 0 < L)
    (hV : Tendsto (fun B => V B / bigScale a b B) atTop (𝓝 L))

include hL hV in
theorem big_volume_eventually_pos : ∀ᶠ B in atTop, 0 < V B := by
  filter_upwards [hV.eventually (lt_mem_nhds hL),eventually_gt_atTop (1 : ℝ)] with B hp hB
  simpa only [zero_mul] using (lt_div_iff₀ (big_scale_pos a b hB)).mp hp

include hL hV in
theorem big_rescale_test {c : ℝ} (hc : 0 < c)
    (hw : Tendsto (fun B => W B / V B) atTop (𝓝 m)) :
    Tendsto (fun B => W (c * B) / V B) atTop (𝓝 (m * c ^ a)) := by
  have hw' : Tendsto (fun B => W B / bigScale a b B) atTop (𝓝 (m * L)) := by
    refine (hw.mul hV).congr' ?_
    filter_upwards [big_volume_eventually_pos hL hV] with B hB
    exact div_mul_div_cancel₀ hB.ne'
  have h := (big_volume_mul hc hw').div hV hL.ne'
  rw [mul_right_comm m L,mul_div_cancel_right₀ _ hL.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  exact div_div_div_cancel_right₀ (big_scale_pos a b hB).ne' _ _

include hL hV in
theorem big_sandwich (h : ∀ ε : ℝ, 0 < ε → ∃ P Q : ℝ → ℝ,
    Tendsto (fun B => P B / V B) atTop (𝓝 (m - ε)) ∧
    Tendsto (fun B => Q B / V B) atTop (𝓝 (m + ε)) ∧
    ∀ᶠ B in atTop, P (Real.exp (-ε) * B) ≤ W B ∧ W B ≤ Q (Real.exp ε * B)) :
    Tendsto (fun B => W B / V B) atTop (𝓝 m) := by
  have hl : Tendsto (fun ε : ℝ => (m - ε) * Real.exp (-ε) ^ a) (𝓝[>] 0) (𝓝 m) := by
    have hc : Continuous (fun ε : ℝ => (m - ε) * Real.exp (-ε) ^ a) :=
      (continuous_const.sub continuous_id).mul
        ((Real.continuous_exp.comp continuous_id.neg).rpow_const
          (fun ε => Or.inl (Real.exp_pos (-ε)).ne'))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hu : Tendsto (fun ε : ℝ => (m + ε) * Real.exp ε ^ a) (𝓝[>] 0) (𝓝 m) := by
    have hc : Continuous (fun ε : ℝ => (m + ε) * Real.exp ε ^ a) :=
      (continuous_const.add continuous_id).mul
        (Real.continuous_exp.rpow_const (fun ε => Or.inl (Real.exp_pos ε).ne'))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨ε,hε,he⟩ := (eventually_mem_nhdsWithin.and
      (hl.eventually (lt_mem_nhds hr))).exists
    obtain ⟨P,_,hp,_,hs⟩ := h ε hε
    filter_upwards [(big_rescale_test hL hV (Real.exp_pos (-ε)) hp).eventually
      (lt_mem_nhds he),hs,big_volume_eventually_pos hL hV] with B hb hB hv
    exact lt_of_lt_of_le hb (div_le_div_of_nonneg_right hB.1 hv.le)
  · intro r hr
    obtain ⟨ε,hε,he⟩ := (eventually_mem_nhdsWithin.and
      (hu.eventually (gt_mem_nhds hr))).exists
    obtain ⟨_,Q,_,hq,hs⟩ := h ε hε
    filter_upwards [(big_rescale_test hL hV (Real.exp_pos ε) hq).eventually
      (gt_mem_nhds he),hs,big_volume_eventually_pos hL hV] with B hb hB hv
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hB.2 hv.le) hb

end Manin
