import Manin.MetricChange
import Manin.MetricIntegral
import Manin.JointTests

/-! §4, p. 30. Change the metric after removing smoothing. Every
uniformity statement expressed by the original filter is retained. -/

namespace Manin

open Filter MeasureTheory Topology Set

variable {P A V ι : Type*} [MeasurableSpace A] [TopologicalSpace A] [MeasurableSpace V]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The arithmetic application supplies these identities from the log
ratios of two adelic metrics and the change in the Tamagawa measure. -/
structure MetricShift (D D' : CountingData P A V) (κ : V →L[ℝ] ℝ) (m : A → V) : Prop where
  continuous : Continuous m
  shift : ∀ x, D'.multiheight x = D.multiheight x + m (D.adelic x)
  adelic : D'.adelic = D.adelic
  pairing : ∀ x, κ (D.multiheight x) = Real.log (D.height x)
  pairing' : ∀ x, κ (D'.multiheight x) = Real.log (D'.height x)
  beta : D'.beta = D.beta
  omega : D'.omega = D.omega.withDensity (fun a => ENNReal.ofReal (Real.exp (-κ (m a))))

variable [CompactSpace A] [T2Space A] [OpensMeasurableSpace A] [BorelSpace V]
    {D D' : CountingData P A V} {κ : V →L[ℝ] ℝ} {m : A → V}
    {dt : Measure V} [dt.IsAddHaarMeasure] {l : Filter ι} {t : ι → V}

/-- Convergence of the complex weighted sums after shifting the multiheight. -/
theorem tendsto_complexWeight_of_metricShift (h : MetricShift D D' κ m)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : TranslatedAlong D dt l t)
    {φ : A → ℂ} {ψ : V → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => ∑' x, complexWeight D' φ ψ (t i) x) l
      (𝓝 ((D'.beta : ℂ) * (∫ a, φ a ∂D'.omega) * (∫ w, ψ w ∂dt))) := by
  obtain ⟨K, hK, hs⟩ := metricTest_support κ h.continuous φ hc
  have hl := tendsto_jointSum h.pairing hb ht (continuous_metricTest κ h.continuous hφ hψ) hK hs
  rw [jointMean, integral_metricTest κ h.continuous h.omega φ ψ dt, ← mul_assoc, ← h.beta] at hl
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  exact tsum_congr fun x =>
    (complexWeight_of_metricChange κ h.pairing h.pairing' h.shift h.adelic φ ψ (t i) x).symm

/-- Transfer (4.1) to the changed metric on the very same family of centers. -/
theorem translatedAlong_of_metricShift (h : MetricShift D D' κ m)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : TranslatedAlong D dt l t) : TranslatedAlong D' dt l t := by
  intro φ g hφ hg hc
  have hψ : Continuous (fun v => (g v : ℂ)) := Complex.continuous_ofReal.comp hg
  have hψc : HasCompactSupport (fun v => (g v : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hl := tendsto_complexWeight_of_metricShift h hb ht hφ hψ hψc
  rw [integral_complex_ofReal] at hl
  refine hl.congr' (Eventually.of_forall fun i => tsum_congr fun x => ?_)
  simp [complexWeight, translatedWeight, div_eq_mul_inv, mul_assoc]

end Manin
