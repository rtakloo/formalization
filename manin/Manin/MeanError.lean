import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §4, p. 30. The limiting mean for a continuous test depending on both
the adelic variable and a compactly supported height variable. -/

namespace Manin

open Filter Topology MeasureTheory Set

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

/-- A uniform bound on the compact set suffices for the integral estimate. -/
theorem norm_height_integral_le (dt : Measure V) [IsFiniteMeasureOnCompacts dt]
    {K : Set V} {f : V → ℂ} {δ : ℝ} (hK : IsCompact K)
    (hs : ∀ v, v ∉ K → f v = 0) (hb : ∀ v ∈ K, ‖f v‖ ≤ δ) :
    ‖∫ v, f v ∂dt‖ ≤ dt.real K * δ := by
  letI : IsFiniteMeasure (dt.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have h := norm_integral_le_of_norm_le_const (μ := dt.restrict K) (f := f)
    ((ae_restrict_mem hK.measurableSet).mono hb)
  rwa [measureReal_restrict_apply_univ, mul_comm] at h

variable {A : Type*}

/-- Compactness in the height variable allows one common neighborhood
of each adelic point, without first countability of the adelic space. -/
theorem continuous_height_integral [TopologicalSpace A] (dt : Measure V)
    [IsFiniteMeasureOnCompacts dt] {F : A × V → ℂ} {K : Set V}
    (hF : Continuous F) (hK : IsCompact K) (hs : ∀ a v, v ∉ K → F (a,v) = 0) :
    Continuous (fun a => ∫ v, F (a,v) ∂dt) := by
  have hi (a : A) : Integrable (fun v => F (a,v)) dt := by
    have hc : Continuous (fun v => F (a,v)) := hF.comp (continuous_const.prodMk continuous_id)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro' hK hK.isClosed (hs a))
  rw [continuous_iff_continuousAt]
  intro a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hε (dt.real K)
  have hc : Continuous (fun p : A × V => ‖F p - F (a,p.2)‖) :=
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
  have hu : ∀ᶠ b in 𝓝 a, ∀ v ∈ K, ‖F (b,v) - F (a,v)‖ < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro v _
    exact (hc.tendsto (a,v)).eventually_lt_const (by simpa using hδ)
  filter_upwards [hu] with b hb
  rw [dist_eq_norm, ← integral_sub (hi b) (hi a)]
  exact (norm_height_integral_le dt hK
    (fun v hv => by simp [hs b v hv, hs a v hv]) (fun v hv => (hb v hv).le)).trans_lt hsmall

theorem integrable_height_integral [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [MeasurableSpace A] [OpensMeasurableSpace A]
    (dt : Measure V) [IsFiniteMeasureOnCompacts dt] (ω : Measure A) [IsFiniteMeasure ω]
    {F : A × V → ℂ} {K : Set V} (hF : Continuous F) (hK : IsCompact K)
    (hs : ∀ a v, v ∉ K → F (a,v) = 0) :
    Integrable (fun a => ∫ v, F (a,v) ∂dt) ω := by
  rw [← integrableOn_univ]
  exact (continuous_height_integral dt hF hK hs).continuousOn.integrableOn_compact isCompact_univ

/-- The total error is controlled by the volume of one fixed support. -/
theorem norm_iterated_integral_le [MeasurableSpace A] (dt : Measure V)
    [IsFiniteMeasureOnCompacts dt] (ω : Measure A) [IsFiniteMeasure ω]
    {F : A × V → ℂ} {K : Set V} {δ : ℝ} (hK : IsCompact K)
    (hs : ∀ a v, v ∉ K → F (a,v) = 0) (hb : ∀ a v, ‖F (a,v)‖ ≤ δ) :
    ‖∫ a, (∫ v, F (a,v) ∂dt) ∂ω‖ ≤ ω.real univ * (dt.real K * δ) := by
  rw [mul_comm (ω.real univ)]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun a => norm_height_integral_le dt hK (hs a) fun v _ => hb a v

end Manin
