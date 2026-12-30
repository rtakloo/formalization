import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §4, smoothing. The measure of a normalized bump f is f(k) dk.
Its mass is carried by the topological support of f. -/

namespace Manin

open MeasureTheory Filter

variable {K : Type*} [MeasurableSpace K]

noncomputable def bumpMeasure (dg : Measure K) (f : K → ℝ) : Measure K :=
  dg.withDensity (fun k => ENNReal.ofReal (f k))

variable [TopologicalSpace K] [OpensMeasurableSpace K] {dg : Measure K} {f : K → ℝ}

theorem isProbabilityMeasure_bumpMeasure (hf : Continuous f) (hfnn : ∀ k, 0 ≤ f k)
    (hn : (∫ k, f k ∂dg) = 1) : IsProbabilityMeasure (bumpMeasure dg f) := by
  constructor
  rw [bumpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ENNReal.toReal_eq_one_iff]
  rwa [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hfnn)
    hf.aestronglyMeasurable] at hn

theorem ae_mem_tsupport_bumpMeasure (hf : Continuous f) :
    ∀ᵐ k ∂bumpMeasure dg f, k ∈ tsupport f := by
  refine (ae_withDensity_iff hf.measurable.ennreal_ofReal).mpr
    (Eventually.of_forall fun k hk => subset_closure ?_)
  show f k ≠ 0
  intro he
  exact hk (by simp [he])

theorem integral_bumpMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : Continuous f) (hfnn : ∀ k, 0 ≤ f k) (F : K → E) :
    (∫ k, F k ∂bumpMeasure dg f) = ∫ k, f k • F k ∂dg := by
  rw [bumpMeasure, integral_withDensity_eq_integral_toReal_smul
    hf.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hfnn _)]

end Manin
