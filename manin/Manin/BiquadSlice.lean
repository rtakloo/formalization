import Manin.BiquadSliceChart
import Manin.BiquadSimplex

/-! Example 9.3. Measure in the boundary coordinates is divided by
the boundary index. On the height-one slice the transverse measure
has an additional factor of 1/5, and the simplex has volume 1/n!. -/
namespace Manin
open MeasureTheory Set

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    {A : Fin n → E} {Δ : E} {C : Set E}
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ))
    (he : ∀ t, e t = ((fun j => t (A j)),t Δ))
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]

include he in
theorem biquad_alpha_index (i : ℕ) (hi : 0 < i)
    (hdt : dt.map e = ENNReal.ofReal (1 / (i : ℝ)) •
      (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ (∀ j, 0 ≤ t (A j)) ∧ 0 ≤ t Δ) :
    (quotientSlice dt (e.trans (biquadSliceChart n)) C).real univ =
      1 / (5 * (i : ℝ) * (n.factorial : ℝ)) := by
  let ν := ENNReal.ofReal (1 / (i : ℝ)) •
    (ENNReal.ofReal (1/5) • (volume : Measure (Fin n → ℝ)))
  have hm : dt.map (e.trans (biquadSliceChart n)) = ν.prod volume := by
    change dt.map (biquadSliceChart n ∘ e) = _
    rw [← Measure.map_map (biquadSliceChart n).continuous.measurable e.continuous.measurable,
      hdt,Measure.map_smul,biquad_slice_chart_map]
    unfold ν
    ext s hs
    rw [Measure.smul_apply,Measure.prod_apply hs,Measure.prod_apply hs]
    simp only [lintegral_smul_measure]
  have hc : Continuous (fun x : Fin n → ℝ => (e.trans (biquadSliceChart n)).symm (x,1)) :=
    (e.trans (biquadSliceChart n)).symm.continuous.comp (continuous_id.prodMk continuous_const)
  rw [quotientSlice_eq dt _ C hm,biquad_slice_directions e he hC,measureReal_def,
    Measure.map_apply hc.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  change ν.real {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} = _
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  unfold ν
  rw [measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,biquad_simplex,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hip.le),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  simp only [one_div,mul_inv_rev]
  ring

include he in
theorem biquad_alpha
    (hdt : dt.map e = ENNReal.ofReal (1/4) •
      (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ (∀ j, 0 ≤ t (A j)) ∧ 0 ≤ t Δ) :
    (quotientSlice dt (e.trans (biquadSliceChart n)) C).real univ =
      1 / (20 * (n.factorial : ℝ)) := by
  have hm : dt.map e = ENNReal.ofReal (1 / ((4 : ℕ) : ℝ)) •
      (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ) := by
    simpa only [Nat.cast_ofNat] using hdt
  rw [biquad_alpha_index e he dt 4 (by decide) hm hC]
  norm_num

end Manin
