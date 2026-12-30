import Manin.Transverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §4, p. 31. Dominated convergence over the transverse coordinate in
(4.8). The chart identifies the slice, and the measure identity specifies
the normalization of the push-forward separately. -/

namespace Manin

open Filter Topology MeasureTheory

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The sole measure bound used here is finiteness on compact sets, as
holds for Haar measure. The same compact K and bound M work for all
sufficiently large B. The exceptional null set in the limit can include
the relative boundary of the slice. -/
theorem tendsto_transverse_integral {ν : Measure W} [IsFiniteMeasureOnCompacts ν]
    {σ : Measure V} {S K : Set W} {M : ℝ} {F : ℝ → W → ℂ} {c : ℂ} {ψ : V → ℂ}
    (e : V ≃L[ℝ] W × ℝ) (hS : MeasurableSet S)
    (hσ : σ = (ν.restrict S).map (fun v => e.symm (v, 1))) (hψ : Continuous ψ)
    (hK : IsCompact K) (hi : ∀ᶠ B in atTop, Integrable (F B) ν)
    (hb : ∀ᶠ B in atTop, ∀ v ∈ K, ‖F B v‖ ≤ M)
    (hz : ∀ᶠ B in atTop, ∀ v ∉ K, F B v = 0)
    (ht : ∀ᵐ v ∂ν, Tendsto (fun B => F B v) atTop
      (𝓝 (S.indicator (fun w => c * ψ (e.symm (w, 1))) v))) :
    Tendsto (fun B => ∫ v, F B v ∂ν) atTop (𝓝 (c * ∫ t, ψ t ∂σ)) := by
  have hbound : Integrable (K.indicator (fun _ => M)) ν :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr hK.measure_lt_top))
  have hdom : ∀ᶠ B in atTop, ∀ᵐ v ∂ν, ‖F B v‖ ≤ K.indicator (fun _ => M) v := by
    filter_upwards [hb, hz] with B hB h0
    apply Eventually.of_forall
    intro v
    by_cases hv : v ∈ K
    · rw [Set.indicator_of_mem hv]
      exact hB v hv
    · rw [Set.indicator_of_not_mem hv, h0 v hv, norm_zero]
  have h := tendsto_integral_filter_of_dominated_convergence _
    (hi.mono (fun _ hB => hB.aestronglyMeasurable)) hdom hbound ht
  have hmap : Continuous (fun v : W => e.symm (v, 1)) :=
    e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  rw [integral_indicator hS, integral_const_mul] at h
  rw [hσ, integral_map_of_stronglyMeasurable hmap.measurable hψ.stronglyMeasurable]
  exact h

end Manin
