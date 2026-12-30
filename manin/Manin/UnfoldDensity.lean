import Manin.Unfold
import Manin.Period
import Manin.BumpMeasure

/-! Place the bump in the measure on the left and the inverse height
in the measure on the right. Here bumpMeasure denotes multiplication
by a nonnegative real density, without any normalization requirement. -/

namespace Manin

open MeasureTheory Set Filter

variable {K E : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : K → ℝ}

theorem integrable_bumpMeasure_iff (dg : Measure K) (hf : Continuous f) (hn : ∀ k, 0 ≤ f k)
    (F : K → E) :
    Integrable F (bumpMeasure dg f) ↔ Integrable (fun k => f k • F k) dg := by
  rw [bumpMeasure, integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _)]

variable [Group K] [IsTopologicalGroup K] [MeasurableMul K]
    {Γ : Subgroup K} {F : K → E} {d : K → ℝ}

/-- The finite window is required only on the bump support. The weight
d need not be bounded, compactly supported or a probability density. -/
theorem integral_period_density (dg : Measure K) [dg.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts dg] (hf : Continuous f) (hfn : ∀ k, 0 ≤ f k)
    (hk : HasCompactSupport f) (hd : Continuous d) (hdn : ∀ k, 0 ≤ d k)
    (hF : Continuous F) {s : Finset Γ}
    (hs : ∀ k ∈ tsupport f, ∀ γ : Γ, γ ∉ s → F ((γ : K) * k) = 0) :
    Integrable (fun k => ∑' γ : Γ, d ((γ : K) * k) • F ((γ : K) * k)) (bumpMeasure dg f) ∧
    Integrable (fun g => periodize Γ f g • F g) (bumpMeasure dg d) ∧
    (∫ k, (∑' γ : Γ, d ((γ : K) * k) • F ((γ : K) * k)) ∂bumpMeasure dg f) =
      ∫ g, periodize Γ f g • F g ∂bumpMeasure dg d := by
  have hw := integral_period_window dg hf hk (hd.smul hF)
    (s := s) (fun k hk' γ hγ => by simp [hs k hk' γ hγ])
  rw [integrable_bumpMeasure_iff dg hf hfn, integrable_bumpMeasure_iff dg hd hdn,
    integral_bumpMeasure hf hfn, integral_bumpMeasure hd hdn]
  simpa only [periodize_inv_tsum, smul_comm (periodize Γ f _) (d _)] using hw

end Manin
