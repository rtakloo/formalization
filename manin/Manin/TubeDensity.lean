import Manin.TubeCondition
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! §6. Raw inverse-height measures in tube averages and measurable charts. -/

namespace Manin

open MeasureTheory Set

variable {G W : Type*} [MeasurableSpace G] {μ ω : Measure G}
    {w : G → W} {κ : W → ℝ} {U : Set G}

theorem restrict_tube_inverse_height
    (hω : ω = μ.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (w g)))))
    (hU : MeasurableSet U) {c : ℝ} (hc : ∀ g ∈ U, κ (w g) = c) :
    ω.restrict U = ENNReal.ofReal (Real.exp (-c)) • μ.restrict U := by
  rw [hω, restrict_withDensity hU, ← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hU] with g hg
  rw [hc g hg]

/-- No positivity or finiteness of the mass of U is required. -/
theorem cond_tube_inverse_height
    (hω : ω = μ.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (w g)))))
    (hU : MeasurableSet U) (hc : ∀ g ∈ U, ∀ k ∈ U, κ (w g) = κ (w k)) :
    ProbabilityTheory.cond ω U = ProbabilityTheory.cond μ U := by
  obtain ⟨c, he⟩ : ∃ c : ℝ, ∀ g ∈ U, κ (w g) = c := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · exact ⟨0, by simp⟩
    · exact ⟨κ (w k), fun g hg => hc g hg k hk⟩
  exact cond_tube_eq_of_restrict_smul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top (restrict_tube_inverse_height hω hU he)

/-- Transport the raw measure through a chart whose log-height agrees
almost everywhere. The chart need not be injective. -/
theorem map_raw_inverse_height {Y : Type*} [MeasurableSpace Y] {p : G → Y}
    {ν : Measure Y} {H : Y → ℝ}
    (hω : ω = μ.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (w g)))))
    (hp : Measurable p) (hmap : μ.map p = ν) (hH : Measurable H)
    (he : ∀ᵐ g ∂μ, H (p g) = κ (w g)) :
    ω.map p = ν.withDensity (fun y => ENNReal.ofReal (Real.exp (-H y))) := by
  rw [hω, ← hmap]
  ext s hs
  rw [Measure.map_apply hp hs, withDensity_apply _ (hp hs), withDensity_apply _ hs,
    setLIntegral_map hs hH.neg.exp.ennreal_ofReal hp]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with g hg
  rw [hg]

end Manin
