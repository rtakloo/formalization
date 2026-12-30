import Manin.LayerOrbit
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Group.Measure

/-! Proposition 6.1, step 2. The normalized average over the translated
slice depends only on the translated set, including for null slices. -/

namespace Manin
open MeasureTheory Set ProbabilityTheory

variable {G : Type*} [MeasurableSpace G] (ν : Measure G)

theorem integral_cond_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set G) (Ψ : G → E) :
    (∫ h, Ψ h ∂ProbabilityTheory.cond ν S) = (ν.real S)⁻¹ • ∫ h in S, Ψ h ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

section Probability

variable [TopologicalSpace G]

theorem slice_probability_of_open [ν.IsOpenPosMeasure] {S : Set G}
    (ho : IsOpen S) (hn : S.Nonempty) (hf : ν S ≠ ⊤) :
    IsProbabilityMeasure (ProbabilityTheory.cond ν S) :=
  cond_isProbabilityMeasure_of_finite (ho.measure_pos ν hn).ne' hf

theorem slice_probability_of_compact_open [Group G] [ν.IsHaarMeasure] {S : Set G}
    (hc : IsCompact S) (ho : IsOpen S) (hn : S.Nonempty) :
    IsProbabilityMeasure (ProbabilityTheory.cond ν S) :=
  slice_probability_of_open ν ho hn hc.measure_lt_top.ne

end Probability

variable [Group G] [MeasurableMul G] [ν.IsMulLeftInvariant]

theorem slice_translate_mass (g : G) (S : Set G) :
    ν ((fun h => g⁻¹ * h) '' S) = ν S := by
  have he : (fun h => g⁻¹ * h) '' S = (fun h => g * h) ⁻¹' S := by
    ext h
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa only [mem_preimage, mul_inv_cancel_left] using hk
    · intro hh
      exact ⟨g * h, hh, inv_mul_cancel_left _ _⟩
  rw [he, measure_preimage_mul]

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left invariance transports both the integral and its normalization. -/
theorem normalized_slice_translate (g : G) (S : Set G) (Ψ : G → E) :
    (ν.real S)⁻¹ • (∫ h in S, Ψ (g⁻¹ * h) ∂ν) =
      (ν.real ((fun h => g⁻¹ * h) '' S))⁻¹ •
        ∫ h in (fun k => g⁻¹ * k) '' S, Ψ h ∂ν := by
  have he : MeasurableEmbedding (fun h => g⁻¹ * h) :=
    (MeasurableEquiv.mulLeft g⁻¹).measurableEmbedding
  rw [measureReal_def, measureReal_def, slice_translate_mass ν g S,
    (measurePreserving_mul_left ν g⁻¹).setIntegral_image_emb he Ψ S]

theorem integral_cond_slice_translate (g : G) (S : Set G) (Ψ : G → E) :
    (∫ h, Ψ (g⁻¹ * h) ∂ProbabilityTheory.cond ν S) =
      ∫ h, Ψ h ∂ProbabilityTheory.cond ν ((fun k => g⁻¹ * k) '' S) := by
  rw [integral_cond_slice, integral_cond_slice, normalized_slice_translate]

theorem slice_average_independent (Ψ : G → E) {g g' : G} {S S' : Set G}
    (he : (fun h => g⁻¹ * h) '' S = (fun h => (g')⁻¹ * h) '' S') :
    (∫ h, Ψ (g⁻¹ * h) ∂ProbabilityTheory.cond ν S) =
      ∫ h, Ψ ((g')⁻¹ * h) ∂ProbabilityTheory.cond ν S' := by
  rw [integral_cond_slice_translate ν g, integral_cond_slice_translate ν g', he]

end Average

/-- The two choices of representative for the slice operator give the
same vector after translation back to the identity. -/
theorem slice_orbit_independent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : G →* (E ≃ₗᵢ[ℂ] E)) (Φ : E) {g g' : G} {S S' : Set G}
    (he : (fun h => g⁻¹ * h) '' S = (fun h => (g')⁻¹ * h) '' S') :
    R g⁻¹ (∫ h, R h Φ ∂ProbabilityTheory.cond ν S) =
      R (g')⁻¹ (∫ h, R h Φ ∂ProbabilityTheory.cond ν S') := by
  rw [translated_orbit_average, translated_orbit_average]
  exact slice_average_independent ν (fun h => R h Φ) he

end Manin
