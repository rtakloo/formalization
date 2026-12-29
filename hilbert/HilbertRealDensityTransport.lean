import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Analysis.Complex.Basic

/-! §25, v1 lines 5673–5766. Construct the measure dz/|z| on both
components of the real unit group and transport the raw integrand. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

def mixedRealUnitsMeasure : Measure ℝˣ :=
  (volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).comap Units.val

theorem mixed_real_val_embedding : MeasurableEmbedding (Units.val : ℝˣ → ℝ) := by
  letI : BorelSpace ℝˣ := by
    constructor
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ) = borel ℝˣ
    rw [BorelSpace.measurable_eq (α := ℝ), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := ℝ)).isInducing.eq_induced]
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).measurableEmbedding

theorem mixed_real_units_map :
    mixedRealUnitsMeasure.map Units.val =
      volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹)) := by
  rw [mixedRealUnitsMeasure, mixed_real_val_embedding.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_not_mem volume] with z hz
  exact ⟨Units.mk0 z hz, rfl⟩

theorem mixed_real_units_sigma_finite : SigmaFinite mixedRealUnitsMeasure := by
  apply SigmaFinite.of_map mixedRealUnitsMeasure mixed_real_val_embedding.measurable.aemeasurable
  rw [mixed_real_units_map]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

theorem mixed_real_density_transport (g : ℝ × ℝ → ℂ) :
    (Integrable (fun p : ℝˣ × ℝ => g (p.1.val,p.2)) (mixedRealUnitsMeasure.prod volume) ↔
      Integrable g ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume)) ∧
    (∫ p : ℝˣ × ℝ, g (p.1.val,p.2) ∂mixedRealUnitsMeasure.prod volume) =
      ∫ p, g p ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume := by
  letI := mixed_real_units_sigma_finite
  have e : MeasurableEmbedding (Prod.map (Units.val : ℝˣ → ℝ) (id : ℝ → ℝ)) :=
    mixed_real_val_embedding.prodMap MeasurableEmbedding.id
  have hp : MeasurePreserving (Prod.map (Units.val : ℝˣ → ℝ) (id : ℝ → ℝ))
      (mixedRealUnitsMeasure.prod volume)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume) := by
    refine ⟨e.measurable, ?_⟩
    rw [← Measure.map_prod_map mixedRealUnitsMeasure (volume : Measure ℝ)
      mixed_real_val_embedding.measurable measurable_id, Measure.map_id, mixed_real_units_map]
  exact ⟨hp.integrable_comp_emb e (g := g), hp.integral_comp e g⟩

end QuadraticTwists.Hilbert.Hecke
