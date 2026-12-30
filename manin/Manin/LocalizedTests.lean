import Manin.BorelUniqueness
import Mathlib.Topology.UrysohnsLemma

/-! §3, (3.5). Localize compact tests before identifying the two Borel
measures. The original weights need only be integrable after localization. -/

namespace Manin

open MeasureTheory Filter Set

theorem exists_compact_cutoff_of_bounded {W : Type*} [MetricSpace W] [ProperSpace W]
    {s : Set W} (hs : Bornology.IsBounded s) :
    ∃ g : W → ℂ, Continuous g ∧ HasCompactSupport g ∧ EqOn g 1 s := by
  obtain ⟨f, hf, _, hk, _⟩ := exists_continuous_one_zero_of_isCompact
    hs.isCompact_closure isClosed_empty (disjoint_empty _)
  refine ⟨fun w => (f w : ℂ), Complex.continuous_ofReal.comp f.continuous,
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero, ?_⟩
  intro w hw
  have hw' : f w = 1 := hf (subset_closure hw)
  exact (congrArg Complex.ofReal hw').trans Complex.ofReal_one

variable {W Y Z : Type*} [MeasurableSpace W] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {u : Y → W} {v : Z → W} {χ : Y → ℂ} {ξ : Z → ℂ}
    {s : Set W} {g : W → ℂ}

theorem indicator_integral_eq_setIntegral_preimage (hu : Measurable u) (hs : MeasurableSet s)
    (χ : Y → ℂ) (μ : Measure Y) :
    (∫ y, χ y * s.indicator (fun _ => (1 : ℂ)) (u y) ∂μ) = ∫ y in u ⁻¹' s, χ y ∂μ := by
  rw [← integral_indicator (hu hs)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : u y ∈ s <;> simp [Set.indicator, hy]

variable [NormedAddCommGroup W] [BorelSpace W] [WeaklyLocallyCompactSpace W] [SigmaCompactSpace W]
    (hu : Measurable u) (hv : Measurable v) (hg : Continuous g) (hk : HasCompactSupport g)
    (hχ : Integrable (fun y => χ y * g (u y)) μ)
    (hξ : Integrable (fun z => ξ z * g (v z)) ν)
    (h : ∀ ψ : W → ℂ, Continuous ψ → HasCompactSupport ψ → EqOn ψ 0 {x | g x = 0} →
      (∫ y, χ y * ψ (u y) ∂μ) = ∫ z, ξ z * ψ (v z) ∂ν)
    (hs : MeasurableSet s) (h1 : EqOn g 1 s)

include hu hv hg hk hχ hξ h hs h1

theorem indicator_integral_eq_of_localized_tests :
    (∫ y, χ y * s.indicator (fun _ => (1 : ℂ)) (u y) ∂μ) =
      ∫ z, ξ z * s.indicator (fun _ => (1 : ℂ)) (v z) ∂ν := by
  have he := boxMeasure_eq_of_compact_tests hu hv hχ hξ (fun ψ hψ _ => by
    have hz : EqOn (fun w => g w * ψ w) 0 {w | g w = 0} := by
      intro w hw
      exact (congrArg (fun a => a * ψ w) (show g w = 0 from hw)).trans (zero_mul _)
    simpa only [mul_assoc] using h _ (hg.mul hψ) (hk.mul_right (f' := ψ)) hz)
  have he' := congrArg (fun m : ComplexMeasure W => m s) he
  dsimp only at he'
  rw [boxMeasure_apply hu hχ hs, boxMeasure_apply hv hξ hs] at he'
  have hx (w : W) : g w * s.indicator (fun _ => (1 : ℂ)) w =
      s.indicator (fun _ => (1 : ℂ)) w := by
    by_cases hw : w ∈ s
    · rw [show g w = 1 from h1 hw, one_mul]
    · rw [indicator_of_not_mem hw, mul_zero]
  simpa only [mul_assoc, hx] using he'

theorem setIntegral_eq_of_localized_tests :
    (∫ y in u ⁻¹' s, χ y ∂μ) = ∫ z in v ⁻¹' s, ξ z ∂ν := by
  rw [← indicator_integral_eq_setIntegral_preimage hu hs,
    ← indicator_integral_eq_setIntegral_preimage hv hs]
  exact indicator_integral_eq_of_localized_tests hu hv hg hk hχ hξ h hs h1

end Manin
