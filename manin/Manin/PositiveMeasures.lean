import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Positive finite measures for the localization following (4.8), §4 p. 31.
The constructors take positive parts of real weights. The evaluation formulas
use explicit nonnegativity hypotheses. Neither construction divides by total mass. -/

namespace Manin

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction

variable {P : Type*}

/-- Weighted atoms at the displacements z. Different indices may coincide. -/
noncomputable def weightedDiracs (s : Finset P) (z w : P → ℝ) : FiniteMeasure ℝ := by
  let m := fun x => ENNReal.ofReal (w x) • Measure.dirac (z x)
  haveI : ∀ x, IsFiniteMeasure (m x) := fun x =>
    Measure.smul_finite (Measure.dirac (z x)) ENNReal.ofReal_ne_top
  exact ⟨∑ x ∈ s, m x, inferInstance⟩

/-- Finite atomic integration needs no continuity of the test function. -/
theorem integral_weightedDiracs_fun {s : Finset P} {z w : P → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (g : ℝ → ℝ) :
    (∫ t, g t ∂(weightedDiracs s z w : Measure ℝ)) = ∑ x ∈ s, w x * g (z x) := by
  change (∫ t, g t ∂(∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac (z x))) = _
  rw [integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw x hx), smul_eq_mul]
  · exact fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top

/-- The bounded continuous tests used for weak convergence. -/
theorem integral_weightedDiracs {s : Finset P} {z w : P → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (g : ℝ →ᵇ ℝ) :
    (∫ t, g t ∂(weightedDiracs s z w : Measure ℝ)) = ∑ x ∈ s, w x * g (z x) :=
  integral_weightedDiracs_fun hw g

/-- Both endpoints are included, even if the atomic measure charges them. -/
theorem weightedDiracs_real_Icc {s : Finset P} {z w : P → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (a b : ℝ) :
    (weightedDiracs s z w : Measure ℝ).real (Icc a b) =
      ∑ x ∈ s.filter (fun x => z x ∈ Icc a b), w x := by
  rw [← integral_indicator_one measurableSet_Icc, integral_weightedDiracs_fun hw, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : z x ∈ Icc a b <;> simp [hx]

/-- Finite measure with density the positive part of f with respect to dz. -/
noncomputable def finiteDensity (f : ℝ → ℝ) (hf : Integrable f) : FiniteMeasure ℝ :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (f x)), isFiniteMeasure_withDensity_ofReal hf.2⟩

/-- In particular, singletons have zero mass in the limiting measure. -/
theorem finiteDensity_absolutelyContinuous {f : ℝ → ℝ} (hf : Integrable f) :
    (finiteDensity f hf : Measure ℝ) ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Recover the restricted integral as real mass. -/
theorem finiteDensity_real_Icc {f : ℝ → ℝ} (hf : Integrable f) (h : ∀ x, 0 ≤ f x)
    (a b : ℝ) : (finiteDensity f hf : Measure ℝ).real (Icc a b) = ∫ x in Icc a b, f x := by
  change (volume.withDensity (fun x => ENNReal.ofReal (f x)) (Icc a b)).toReal = _
  rw [withDensity_apply _ measurableSet_Icc]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h)
    hf.aestronglyMeasurable.restrict).symm

/-- Integrals against bounded continuous tests for the limiting density. -/
theorem integral_finiteDensity {f : ℝ → ℝ} (hf : Integrable f) (h : ∀ x, 0 ≤ f x)
    (g : ℝ →ᵇ ℝ) :
    (∫ t, g t ∂(finiteDensity f hf : Measure ℝ)) = ∫ t, f t * g t := by
  change (∫ t, g t ∂volume.withDensity (fun x => ENNReal.ofReal (f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (h _), smul_eq_mul]

end Manin
