import Manin.FromGenerators
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Example 9.3. In coordinates dual to the toric boundary and
the hyperplane, the anticanonical coordinate is ∑ xⱼ + 5y.
The last-coordinate dilation contributes a factor of 1/5. -/
namespace Manin
open MeasureTheory Set

noncomputable def biquadSliceChart (n : ℕ) :
    ((Fin n → ℝ) × ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun t => (t.1, (∑ j, t.1 j) + 5 * t.2)
       invFun := fun t => (t.1, (t.2 - ∑ j, t.1 j) / 5)
       left_inv := by
         rintro ⟨x,y⟩
         refine Prod.ext rfl ?_
         change (((∑ j, x j) + 5 * y) - ∑ j, x j) / 5 = y
         ring
       right_inv := by
         rintro ⟨x,y⟩
         refine Prod.ext rfl ?_
         change (∑ j, x j) + 5 * ((y - ∑ j, x j) / 5) = y
         ring
       map_add' := by
         rintro ⟨x,y⟩ ⟨u,v⟩
         refine Prod.ext rfl ?_
         change (∑ j, (x j + u j)) + 5 * (y+v) =
           ((∑ j, x j) + 5 * y) + ((∑ j, u j) + 5 * v)
         rw [Finset.sum_add_distrib]
         ring
       map_smul' := by
         rintro c ⟨x,y⟩
         refine Prod.ext rfl ?_
         change (∑ j, c * x j) + 5 * (c*y) = c * ((∑ j, x j) + 5 * y)
         rw [← Finset.mul_sum]
         ring } : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] ((Fin n → ℝ) × ℝ))

theorem biquad_slice_chart_map (n : ℕ) :
    ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)).map (biquadSliceChart n) =
      (ENNReal.ofReal (1/5) • (volume : Measure (Fin n → ℝ))).prod volume := by
  let g : (Fin n → ℝ) → ℝ → ℝ := fun x y => (∑ j, x j) + 5*y
  have hm : Measurable (Function.uncurry g) :=
    (biquadSliceChart n).continuous.snd.measurable
  have hg (x : Fin n → ℝ) :
      (volume : Measure ℝ).map (g x) = ENNReal.ofReal (1/5) • volume := by
    change Measure.map (((∑ j, x j) + ·) ∘ ((5 : ℝ) * ·)) volume = _
    rw [← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      Real.map_volume_mul_left (by norm_num : (5 : ℝ) ≠ 0),
      Measure.map_smul,map_add_left_eq_self]
    rw [abs_of_nonneg (by norm_num : 0 ≤ (5 : ℝ)⁻¹),one_div]
  have h : ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)).map
      (biquadSliceChart n) =
      (volume : Measure (Fin n → ℝ)).prod (ENNReal.ofReal (1/5) • (volume : Measure ℝ)) :=
    ((MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product hm
      (Filter.Eventually.of_forall hg)).map_eq
  rw [h]
  ext s hs
  rw [Measure.prod_apply hs,Measure.prod_apply hs,lintegral_smul_measure]
  simp only [Measure.smul_apply,smul_eq_mul]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Fin n → E} {Δ : E} {C : Set E}
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ))
    (he : ∀ t, e t = ((fun j => t (A j)),t Δ))

include he in
theorem biquad_slice_anticanonical (t : E →L[ℝ] ℝ) :
    (e.trans (biquadSliceChart n) t).2 = t ((∑ j, A j) + (5 : ℝ) • Δ) := by
  change (∑ j, (e t).1 j) + 5 * (e t).2 = _
  rw [he,map_add,map_sum,map_smul,smul_eq_mul]

theorem biquad_slice_dual
    (hC : C = {z | ∃ (u : Fin n → ℝ) (v : ℝ), (∀ j, 0 ≤ u j) ∧ 0 ≤ v ∧
      z = (∑ j, u j • A j) + v • Δ}) (t : E →L[ℝ] ℝ) :
    t ∈ dualRegion C ↔ (∀ j, 0 ≤ t (A j)) ∧ 0 ≤ t Δ := by
  rw [hC]
  constructor
  · intro h
    constructor
    · intro i
      apply h (A i)
      refine ⟨fun j => if j = i then 1 else 0,0,fun j => ?_,le_rfl,?_⟩
      · by_cases hij : j = i <;> simp [hij]
      · simp [ite_smul]
    · exact h Δ ⟨fun _ => 0,1,fun _ => le_rfl,zero_le_one,by simp⟩
  · rintro ⟨ha,hb⟩ _ ⟨u,v,hu,hv,rfl⟩
    rw [map_add,map_sum,map_smul,smul_eq_mul]
    refine add_nonneg (Finset.sum_nonneg (fun j _ => ?_)) (mul_nonneg hv hb)
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (hu j) (ha j)

include he in
theorem biquad_slice_directions
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ (∀ j, 0 ≤ t (A j)) ∧ 0 ≤ t Δ) :
    sliceDirections (e.trans (biquadSliceChart n)) C =
      {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} := by
  ext x
  let t := (e.trans (biquadSliceChart n)).symm (x,1)
  have ht : ((fun j => t (A j)),t Δ) = (x,(1 - ∑ j, x j) / 5) := by
    rw [← he]
    exact e.apply_symm_apply ((biquadSliceChart n).symm (x,1))
  obtain ⟨hA,hΔ⟩ := Prod.mk.inj ht
  change t ∈ dualRegion C ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1
  rw [hC,hΔ]
  apply and_congr
  · exact forall_congr' (fun j => by rw [show t (A j) = x j from congrFun hA j])
  · constructor <;> intro h <;> linarith

end Manin
