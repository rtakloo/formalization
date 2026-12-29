import HilbertRealDensityTransport
import Mathlib.MeasureTheory.Integral.Pi

/-! §25, v1 lines 5700–5735. Transport the integral of the norm before
multiplication over the real places. The function is the raw test,
with the reciprocal absolute value present only in the measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

theorem mixed_real_norm_transport (g : ℝ × ℝ → ℂ) :
    (∫ p : ℝˣ × ℝ, ‖g (p.1.val,p.2)‖ ∂mixedRealUnitsMeasure.prod volume) =
      ∫ p, ‖g p‖ ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume := by
  letI := mixed_real_units_sigma_finite
  have e : MeasurableEmbedding (Prod.map (Units.val : ℝˣ → ℝ) (id : ℝ → ℝ)) :=
    mixed_real_val_embedding.prodMap MeasurableEmbedding.id
  have hp : MeasurePreserving (Prod.map (Units.val : ℝˣ → ℝ) (id : ℝ → ℝ))
      (mixedRealUnitsMeasure.prod volume)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume) := by
    refine ⟨e.measurable, ?_⟩
    rw [← Measure.map_prod_map mixedRealUnitsMeasure (volume : Measure ℝ)
      mixed_real_val_embedding.measurable measurable_id, Measure.map_id, mixed_real_units_map]
  exact hp.integral_comp e (fun x => ‖g x‖)

theorem mixed_real_pi_norm_transport {ι : Type} [Fintype ι] (g : ι → ℝ × ℝ → ℂ)
    (hg : ∀ i, Integrable (g i)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume)) :
    let μ := Measure.pi fun _ : ι => mixedRealUnitsMeasure.prod (volume : Measure ℝ)
    let f := fun p : ι → ℝˣ × ℝ => ∏ i, g i ((p i).1.val, (p i).2)
    Integrable f μ ∧
    (∫ p, ‖f p‖ ∂μ) =
      ∏ i, ∫ p, ‖g i p‖ ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume ∧
    (∫ p, f p ∂μ) =
      ∏ i, ∫ p, g i p ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume := by
  intro μ f
  letI := mixed_real_units_sigma_finite
  let m := mixedRealUnitsMeasure.prod (volume : Measure ℝ)
  let h := fun (i : ι) (p : ℝˣ × ℝ) => g i (p.1.val,p.2)
  have hi : ∀ i, Integrable (h i) m :=
    fun i => (mixed_real_density_transport (g i)).1.mpr (hg i)
  letI : MeasureSpace (ℝˣ × ℝ) := { volume := m }
  letI : SigmaFinite (volume : Measure (ℝˣ × ℝ)) := show SigmaFinite m by unfold m; infer_instance
  refine ⟨Integrable.fintype_prod_dep (f := h) hi, ?_, ?_⟩
  · simp only [f,norm_prod]
    exact (integral_fintype_prod_eq_prod ι (E := fun _ => ℝˣ × ℝ) (fun i p => ‖h i p‖)).trans
      (Finset.prod_congr rfl fun i _ => mixed_real_norm_transport (g i))
  exact (integral_fintype_prod_eq_prod ι h).trans
    (Finset.prod_congr rfl fun i _ => (mixed_real_density_transport (g i)).2)

end QuadraticTwists.Hilbert.Hecke
