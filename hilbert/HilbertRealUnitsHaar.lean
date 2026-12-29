import HilbertRealDensityTransport
import Mathlib.MeasureTheory.Group.Measure

/-! §25, v1 lines 5673–5766. The real multiplicative measure on both signs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

theorem mixed_real_density_scale (a : ℝ) (ha : a ≠ 0) :
    (volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).map (a * ·) =
      volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹)) := by
  let f := fun z : ℝ => ENNReal.ofReal (|z|⁻¹)
  have hf : Measurable f := by unfold f; fun_prop
  have hm : Measurable (a * · : ℝ → ℝ) := measurable_const_mul a
  ext1 s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  conv_rhs => rw [← Real.smul_map_volume_mul_left ha]
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, setLIntegral_map hs hf hm,
    ← lintegral_const_mul _ (f := fun x => f (a * x)) (hf.comp hm)]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (|z|⁻¹) = ENNReal.ofReal |a| * ENNReal.ofReal (|a*z|⁻¹)
  rw [← ENNReal.ofReal_mul (abs_nonneg a), abs_mul, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]

theorem mixed_real_units_invariant : Measure.IsMulLeftInvariant mixedRealUnitsMeasure := by
  letI : BorelSpace ℝˣ := by
    constructor
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ) = borel ℝˣ
    rw [BorelSpace.measurable_eq (α := ℝ), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := ℝ)).isInducing.eq_induced]
  constructor
  intro a
  have h : (mixedRealUnitsMeasure.map (a * ·)).map Units.val =
      mixedRealUnitsMeasure.map Units.val := by
    rw [Measure.map_map mixed_real_val_embedding.measurable (measurable_const_mul a)]
    change mixedRealUnitsMeasure.map ((a.val * ·) ∘ Units.val) = _
    rw [← Measure.map_map (measurable_const_mul a.val) mixed_real_val_embedding.measurable,
      mixed_real_units_map, mixed_real_density_scale a.val a.ne_zero]
  simpa only [mixed_real_val_embedding.comap_map] using
    congrArg (Measure.comap (Units.val : ℝˣ → ℝ)) h

theorem mixed_real_units_haar : Measure.IsHaarMeasure mixedRealUnitsMeasure := by
  refine { toIsMulLeftInvariant := mixed_real_units_invariant
           lt_top_of_isCompact := ?_
           open_pos := ?_ }
  · intro K hK
    have hC := hK.image (Units.continuous_val (M := ℝ))
    obtain ⟨C,hC'⟩ := hK.bddAbove_image
      (Units.continuous_val.abs.inv₀ (fun x : ℝˣ => abs_ne_zero.mpr x.ne_zero)).continuousOn
    rw [mixedRealUnitsMeasure, mixed_real_val_embedding.comap_apply, withDensity_apply _ hC.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_) ?_
    · filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      obtain ⟨x,hx,rfl⟩ := hz
      exact ENNReal.ofReal_le_ofReal (show |x.val|⁻¹ ≤ C from hC' ⟨x,hx,rfl⟩)
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC.measure_lt_top
  · intro U hU hne hzero
    rw [mixedRealUnitsMeasure, mixed_real_val_embedding.comap_apply] at hzero
    apply ((IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).isOpenMap _ hU).measure_ne_zero
      (hne.image Units.val) (μ := volume)
    refine withDensity_absolutelyContinuous' (by fun_prop) ?_ hzero
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_not_mem volume] with z hz
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hz))).ne'

end QuadraticTwists.Hilbert.Hecke
