import HilbertRealUnitWindowMass
import HilbertRealNormTransport

/-! §25, v1 lines 5673–5766. Regroup the separate real multiplicative and
additive tuples of the projected integral. The raw local functions take
field arguments. Their density occurs only in the measures. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

theorem mixed_real_separated {ι : Type} [Fintype ι] (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (g : ι → ℝ × ℝ → ℂ)
    (hg : ∀ i, Integrable (g i)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume)) :
    let μ := (Measure.pi fun _ : ι => ρ).prod (Measure.pi fun _ : ι => (volume : Measure ℝ))
    let f := fun p : (ι → ℝˣ) × (ι → ℝ) => ∏ i, g i ((p.1 i).val, p.2 i)
    Integrable f μ ∧
    (∫ p, ‖f p‖ ∂μ) =
      ∏ i, ∫ p, ‖g i p‖ ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume ∧
    (∫ p, f p ∂μ) =
      ∏ i, ∫ p, g i p ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume := by
  rw [mixed_real_unit_window_unique ρ hρ]
  letI := mixed_real_units_sigma_finite
  let F := fun p : ι → ℝˣ × ℝ => ∏ i, g i ((p i).1.val, (p i).2)
  have hp := (measurePreserving_arrowProdEquivProdArrow ℝˣ ℝ ι
    (fun _ => mixedRealUnitsMeasure) (fun _ => volume)).symm
  obtain ⟨hi,hn,hv⟩ := mixed_real_pi_norm_transport g hg
  exact ⟨(hp.integrable_comp_emb
    (MeasurableEquiv.arrowProdEquivProdArrow ℝˣ ℝ ι).symm.measurableEmbedding (g := F)).mpr hi,
    (hp.integral_comp' (fun x => ‖F x‖)).trans hn, (hp.integral_comp' F).trans hv⟩

end QuadraticTwists.Hilbert.Hecke
