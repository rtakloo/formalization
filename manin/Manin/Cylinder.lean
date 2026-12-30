import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

/-! Lemma 3.3, Step 2. Exhaustion first supplies integrability of the
nonnegative test. The twisted test then follows by domination. -/

namespace Manin

open Filter MeasureTheory Topology Set
open scoped ENNReal

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {E : ℕ → Set Y}
    {f : Y → ℝ} {b : ℝ}

/-- A finite limit of integrals on an increasing exhaustion suffices.
No finiteness of the ambient measure or of the cylinders is required. -/
theorem integrable_of_cylinder_limit (hm : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hU : (⋃ n, E n) = univ) (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hi : ∀ n, IntegrableOn f (E n) μ)
    (ht : Tendsto (fun n => ∫ y in E n, f y ∂μ) atTop (𝓝 b)) :
    Integrable f μ ∧ (∫ y, f y ∂μ) = b := by
  let ν := μ.withDensity (fun y => ‖f y‖ₑ)
  have he (n : ℕ) : ν (E n) = ENNReal.ofReal (∫ y in E n, f y ∂μ) := by
    unfold ν
    rw [withDensity_apply _ (hm n), ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
  have hlim : Tendsto (ν ∘ E) atTop (𝓝 (ENNReal.ofReal b)) :=
    (ENNReal.tendsto_ofReal ht).congr' (Eventually.of_forall fun n => (he n).symm)
  have htotal := tendsto_nhds_unique (tendsto_measure_iUnion_atTop hmono) hlim
  rw [hU] at htotal
  have hfi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    unfold ν at htotal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htotal
    exact htotal.trans_lt ENNReal.ofReal_lt_top
  have hu : IntegrableOn f (⋃ n, E n) μ := by rwa [hU, integrableOn_univ]
  have h := tendsto_setIntegral_of_monotone hm hmono hu
  rw [hU, setIntegral_univ] at h
  exact ⟨hfi, tendsto_nhds_unique h ht⟩

/-- Complex tests dominated by the untwisted test converge along the same exhaustion. -/
theorem tendsto_cylinder_dominated (hm : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hU : (⋃ n, E n) = univ) (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hi : ∀ n, IntegrableOn f (E n) μ)
    (ht : Tendsto (fun n => ∫ y in E n, f y ∂μ) atTop (𝓝 b))
    {g : Y → ℂ} (hg : Measurable g) (hd : ∀ y, ‖g y‖ ≤ f y) :
    Integrable g μ ∧
      Tendsto (fun n => ∫ y in E n, g y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have hfi := (integrable_of_cylinder_limit hm hmono hU hf hn hi ht).1
  have hgi : Integrable g μ := hfi.mono' hg.aestronglyMeasurable (Eventually.of_forall hd)
  have hu : IntegrableOn g (⋃ n, E n) μ := by rwa [hU, integrableOn_univ]
  exact ⟨hgi, by simpa only [hU, setIntegral_univ] using
    tendsto_setIntegral_of_monotone hm hmono hu⟩

end Manin
