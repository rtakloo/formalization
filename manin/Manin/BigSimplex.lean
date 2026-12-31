import Manin.BigOrthant
import Manin.BiquadSimplex
import Manin.FromGenerators

/-! Proposition 11.1. Quotient measure of the positive height-one
slice. The dimension n is the number of critical divisors minus one. -/
namespace Manin
open MeasureTheory Set

variable {n : ℕ} (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)

theorem big_simplex_mass :
    (ENNReal.ofReal (1 / ∏ j, ℓ j) • (volume : Measure (Fin n → ℝ))).real
      {x | (∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (x,1) j)} =
      1 / ((n.factorial : ℝ) * ∏ j, ℓ j) := by
  have hp : 0 < ∏ j, ℓ j := Finset.prod_pos (fun j _ => hℓ j)
  have hs : {x | (∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (x,1) j)} =
      {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} := by
    ext x
    exact big_orthant_unit ℓ hℓ x
  rw [hs,measureReal_ennreal_smul_apply,biquad_simplex,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hp.le)]
  simp only [one_div,mul_inv_rev]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {A : Fin (n+1) → E}

theorem big_simplex_dual
    (hC : C = {z | ∃ u : Fin (n+1) → ℝ, (∀ j, 0 ≤ u j) ∧ z = ∑ j, u j • A j})
    (t : E →L[ℝ] ℝ) : t ∈ dualRegion C ↔ ∀ j, 0 ≤ t (A j) := by
  rw [hC]
  constructor
  · intro h i
    apply h (A i)
    refine ⟨fun j => if j = i then 1 else 0,fun j => ?_,?_⟩
    · by_cases hij : j = i <;> simp [hij]
    · simp [ite_smul]
  · rintro h _ ⟨u,hu,rfl⟩
    rw [map_sum]
    refine Finset.sum_nonneg (fun j _ => ?_)
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (hu j) (h j)

variable (e : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin (n+1) → ℝ))

theorem big_simplex_height (he : ∀ t j, e t j = t (A j)) (t : E →L[ℝ] ℝ) :
    (e.trans (bigOrthantChart ℓ hℓ) t).2 = t (∑ j, ℓ j • A j) := by
  change (bigOrthantChart ℓ hℓ (e t)).2 = _
  rw [big_orthant_height,map_sum]
  simp only [he,map_smul,smul_eq_mul]

theorem big_simplex_directions
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ ∀ j, 0 ≤ e t j) :
    sliceDirections (e.trans (bigOrthantChart ℓ hℓ)) C =
      {x | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (x,1) j} := by
  ext x
  change e.symm ((bigOrthantChart ℓ hℓ).symm (x,1)) ∈ dualRegion C ↔
    ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (x,1) j
  rw [hC,e.apply_symm_apply]

variable [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]

theorem big_simplex (hdt : dt.map e = volume)
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ ∀ j, 0 ≤ e t j) :
    (quotientSlice dt (e.trans (bigOrthantChart ℓ hℓ)) C).real univ =
      1 / ((n.factorial : ℝ) * ∏ j, ℓ j) := by
  let ν := ENNReal.ofReal (1 / ∏ j, ℓ j) • (volume : Measure (Fin n → ℝ))
  have hm : dt.map (e.trans (bigOrthantChart ℓ hℓ)) = ν.prod volume := by
    change dt.map (bigOrthantChart ℓ hℓ ∘ e) = _
    rw [← Measure.map_map (bigOrthantChart ℓ hℓ).continuous.measurable
      e.continuous.measurable,hdt,big_orthant_map]
  have hc : Continuous (fun x : Fin n → ℝ => (e.trans (bigOrthantChart ℓ hℓ)).symm (x,1)) :=
    (e.trans (bigOrthantChart ℓ hℓ)).symm.continuous.comp (continuous_id.prodMk continuous_const)
  rw [quotientSlice_eq dt _ C hm,big_simplex_directions ℓ hℓ e hC,measureReal_def,
    Measure.map_apply hc.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  exact big_simplex_mass ℓ hℓ

theorem big_simplex_of_generators (he : ∀ t j, e t j = t (A j))
    (hdt : dt.map e = volume)
    (hC : C = {z | ∃ u : Fin (n+1) → ℝ, (∀ j, 0 ≤ u j) ∧ z = ∑ j, u j • A j}) :
    (quotientSlice dt (e.trans (bigOrthantChart ℓ hℓ)) C).real univ =
      1 / ((n.factorial : ℝ) * ∏ j, ℓ j) := by
  apply big_simplex ℓ hℓ e dt hdt
  intro t
  simp only [he,big_simplex_dual hC]

end Manin
