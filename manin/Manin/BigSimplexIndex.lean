import Manin.BigSimplex

/-! Proposition 11.1: retain the boundary-lattice index in the positive
height-one slice calculation. The hypothesis on `dt.map e` is the exact
measure identification still to be supplied by the arithmetic geometry. -/

namespace Manin

open MeasureTheory Set

variable {n : ℕ} (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)

theorem big_simplex_mass_index (i : ℕ) (hi : 0 < i) :
    (ENNReal.ofReal (1 / (i : ℝ)) •
      (ENNReal.ofReal (1 / ∏ j, ℓ j) • (volume : Measure (Fin n → ℝ)))).real
      {x | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (x, 1) j} =
      1 / ((i : ℝ) * (n.factorial : ℝ) * ∏ j, ℓ j) := by
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  rw [measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hip.le),
    big_simplex_mass ℓ hℓ]
  simp only [one_div, mul_inv_rev]
  ac_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    {C : Set E}
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin (n+1) → ℝ))
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]

theorem big_simplex_index (i : ℕ) (hi : 0 < i)
    (hdt : dt.map e = ENNReal.ofReal (1 / (i : ℝ)) •
      (volume : Measure (Fin (n+1) → ℝ)))
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ ∀ j, 0 ≤ e t j) :
    (quotientSlice dt (e.trans (bigOrthantChart ℓ hℓ)) C).real univ =
      1 / ((i : ℝ) * (n.factorial : ℝ) * ∏ j, ℓ j) := by
  let ν := ENNReal.ofReal (1 / (i : ℝ)) •
    (ENNReal.ofReal (1 / ∏ j, ℓ j) • (volume : Measure (Fin n → ℝ)))
  have hm : dt.map (e.trans (bigOrthantChart ℓ hℓ)) = ν.prod volume := by
    change dt.map (bigOrthantChart ℓ hℓ ∘ e) = _
    rw [← Measure.map_map (bigOrthantChart ℓ hℓ).continuous.measurable
      e.continuous.measurable, hdt, Measure.map_smul, big_orthant_map]
    unfold ν
    ext s hs
    rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs]
    simp only [lintegral_smul_measure]
  have hc : Continuous (fun x : Fin n → ℝ =>
      (e.trans (bigOrthantChart ℓ hℓ)).symm (x, 1)) :=
    (e.trans (bigOrthantChart ℓ hℓ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  rw [quotientSlice_eq dt _ C hm, big_simplex_directions ℓ hℓ e hC,
    measureReal_def, Measure.map_apply hc.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact big_simplex_mass_index ℓ hℓ i hi

end Manin
