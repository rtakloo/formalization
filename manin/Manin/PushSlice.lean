import Manin.DiscreteSlice

/-! §4. The map and point measure in equation (4.8). -/


namespace Manin

open MeasureTheory

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- The inverse-height measure μ before rescaling in §4. -/
noncomputable def inverseHeightMeasure (D : CountingData P A V) : Measure (A × V) :=
  Measure.sum fun x => ENNReal.ofReal ((D.height x)⁻¹) • Measure.dirac (D.adelic x, D.multiheight x)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def sliceMap (κ : V →L[ℝ] ℝ) (B : ℝ) (p : A × V) : A × V × ℝ :=
  (p.1, (Real.log B)⁻¹ • p.2, κ p.2 - Real.log B)

variable [BorelSpace V]

theorem measurable_sliceMap (κ : V →L[ℝ] ℝ) (B : ℝ) :
    Measurable (sliceMap (A := A) κ B) :=
  measurable_fst.prodMk
    (((continuous_const.smul continuous_id).measurable.comp measurable_snd).prodMk
      ((κ.continuous.sub continuous_const).measurable.comp measurable_snd))

/-- The left-hand measure of (4.8), including its logarithmic normalization. -/
theorem map_inverseHeightMeasure (D : CountingData P A V) (κ : V →L[ℝ] ℝ)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) {B : ℝ} (hB : 1 < B) :
    ENNReal.ofReal ((Real.log B ^ (D.b - 1))⁻¹) •
      (inverseHeightMeasure D).map (sliceMap κ B) = discreteSlice D B := by
  have hπ := measurable_sliceMap (A := A) κ B
  ext s hs
  rw [Measure.smul_apply, Measure.map_apply hπ hs, inverseHeightMeasure,
    Measure.sum_apply _ (hπ hs), smul_eq_mul, ← ENNReal.tsum_mul_left,
    discreteSlice, Measure.sum_apply _ hs]
  refine tsum_congr fun x => ?_
  rw [← Measure.map_apply hπ hs, Measure.map_smul, Measure.map_dirac hπ, discreteSliceAtom,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (Real.log_pos hB).le _)),
    div_eq_mul_inv, mul_comm ((D.height x)⁻¹)]
  simp only [sliceMap, hh]

end Manin
