import HilbertRealUnitsHaar
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! §25. Calibrate the real unit window in the idele box using dz/|z|.
The converse uses Haar invariance on the entire group, including negative units. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

theorem mixed_real_unit_window_mass :
    mixedRealUnitsMeasure (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) := by
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 1 2) volume := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le zero_lt_one hx.1).ne'
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioc (1:ℝ) 2)] (fun x => x⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr (zero_le_one.trans hx.1.le)
  have hlog : (∫ x : ℝ in Set.Ioc 1 2, x⁻¹) = Real.log 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
      integral_inv_of_pos zero_lt_one (by norm_num), div_one]
  rw [← Measure.map_apply mixed_real_val_embedding.measurable measurableSet_Ioo,
    mixed_real_units_map, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hlog, ofReal_integral_eq_lintegral_ofReal hi hp]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [abs_of_pos (lt_trans zero_lt_one hx.1)]

theorem mixed_real_unit_window_unique (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2)) :
    ρ = mixedRealUnitsMeasure := by
  letI : BorelSpace ℝˣ := by
    constructor
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ) = borel ℝˣ
    rw [BorelSpace.measurable_eq (α := ℝ), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := ℝ)).isInducing.eq_induced]
  letI : LocallyCompactSpace ℝˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).locallyCompactSpace
  letI : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
  letI := mixed_real_units_haar
  have h := Measure.isMulLeftInvariant_eq_smul ρ mixedRealUnitsMeasure
  let c := Measure.haarScalarFactor ρ mixedRealUnitsMeasure
  have hc : (c : ℝ≥0∞) = 1 := by
    apply (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr
      (Real.log_pos (by norm_num : (1:ℝ) < 2))).ne' ENNReal.ofReal_ne_top).mp
    rw [h, Measure.smul_apply, mixed_real_unit_window_mass] at hρ
    rw [one_mul]
    exact hρ
  refine h.trans ?_
  change c • mixedRealUnitsMeasure = mixedRealUnitsMeasure
  rw [show c = 1 from ENNReal.coe_injective (by simpa using hc), one_smul]

end QuadraticTwists.Hilbert.Hecke
