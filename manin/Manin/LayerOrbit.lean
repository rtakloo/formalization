import Manin.CentralContraction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Lemma 5.1 and Proposition 6.1. Integrability of continuous unitary
orbits and preservation of phases under translated averages. -/

namespace Manin
open MeasureTheory Filter

variable {G E : Type*} [MeasurableSpace G]

section Integrability

variable [TopologicalSpace G] [OpensMeasurableSpace G]

theorem integrable_continuous_phase (μ : Measure G) [IsFiniteMeasure μ] {χ : G → ℂ}
    (hχ : Continuous χ) (hn : ∀ g, ‖χ g‖ = 1) : Integrable χ μ :=
  (integrable_const (1 : ℝ)).mono' hχ.aestronglyMeasurable (Eventually.of_forall fun g => (hn g).le)

variable [Group G] [SecondCountableTopology G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The range of the continuous orbit is separable since G is second countable.
The ambient Hilbert space need not be second countable. -/
theorem integrable_unitary_orbit (R : G →* (E ≃ₗᵢ[ℂ] E)) (μ : Measure G)
    [IsFiniteMeasure μ] {Φ : E} (hc : Continuous (fun g => R g Φ)) :
    Integrable (fun g => R g Φ) μ :=
  (integrable_const ‖Φ‖).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun g => ((R g).norm_map Φ).le)

end Integrability

variable [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : G →* (E ≃ₗᵢ[ℂ] E)) (μ : Measure G) {Φ : E}

/-- Move the outer translation inside the average. -/
theorem translated_orbit_average (k : G) (Φ : E) :
    R k (∫ g, R g Φ ∂μ) = ∫ g, R (k * g) Φ ∂μ := by
  simpa only [map_mul R, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
    ((R k).toContinuousLinearEquiv.integral_comp_comm (μ := μ) (fun g => R g Φ)).symm

/-- A common phase on the orbit persists under the translated averages
used in the slice operator, where k is the inverse of a chosen point. -/
theorem phase_on_translated_average (k : G) (T : E ≃ₗᵢ[ℂ] E) {a : ℂ}
    (he : ∀ g, T (R g Φ) = a • R g Φ) :
    T (R k (∫ g, R g Φ ∂μ)) = a • R k (∫ g, R g Φ ∂μ) := by
  rw [translated_orbit_average R μ k]
  have hi : T (∫ g, R (k * g) Φ ∂μ) = ∫ g, T (R (k * g) Φ) ∂μ :=
    (T.toContinuousLinearEquiv.integral_comp_comm _).symm
  rw [hi]
  simp only [he, integral_smul]

theorem invariant_on_translated_average (k : G) (T : E ≃ₗᵢ[ℂ] E)
    (he : ∀ g, T (R g Φ) = R g Φ) :
    T (R k (∫ g, R g Φ ∂μ)) = R k (∫ g, R g Φ ∂μ) := by
  simpa only [one_smul] using phase_on_translated_average R μ (Φ := Φ) k T (a := 1)
    (fun g => (he g).trans (one_smul ℂ _).symm)

/-- In the central layer the required phase identity follows by conjugation. -/
theorem central_phase_on_translated_average {F : Type*} {Z : Set G} {c : G → F}
    {θ : F → ℂ} (k : G) (hphase : ∀ z ∈ Z, R z Φ = θ (c z) • Φ)
    (hconj : ∀ z ∈ Z, ∀ a, a⁻¹ * z * a ∈ Z ∧ c (a⁻¹ * z * a) = c z)
    {z : G} (hz : z ∈ Z) :
    R z (R k (∫ g, R g Φ ∂μ)) = θ (c z) • R k (∫ g, R g Φ ∂μ) :=
  phase_on_translated_average R μ k (R z) (phase_on_translate R hphase hconj hz)

end Manin
