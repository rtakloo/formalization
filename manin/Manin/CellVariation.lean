import Manin.CellMeasures

/-! §3, Lemma 3.2. Variation bound from errors in the cell integrals.
The absolute values are taken after integrating the phases on each cell. -/

namespace Manin
open MeasureTheory Set Filter Topology Asymptotics

variable {W Y ι : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure Y} [IsFiniteMeasure μ] {u : Y → W} {χ : Y → ℂ}
    {C : ι → Set Y} {w : ι → W}

theorem complexMeasure_sum_apply (T : Finset ι) (m : ι → ComplexMeasure W) (s : Set W) :
    (∑ i ∈ T, m i) s = ∑ i ∈ T, m i s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,VectorMeasure.add_apply,ih]

theorem norm_atomMeasure_sub_le (w : W) (a b : ℂ) {s : Set W} (hs : MeasurableSet s) :
    ‖atomMeasure w a s - atomMeasure w b s‖ ≤ ‖a - b‖ := by
  rw [atomMeasure_apply _ _ hs,atomMeasure_apply _ _ hs]
  by_cases h : w ∈ s <;> simp [h]

theorem variation_of_cell_integrals [Fintype ι] (hu : Measurable u) (hi : Integrable χ μ)
    (hn : ∀ y, ‖χ y‖ ≤ 1) (hc : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hw : ∀ i, ∀ y ∈ C i, u y = w i) (a : ι → ℂ) :
    PartitionVariationLE (boxMeasure μ u χ - ∑ i, atomMeasure (w i) (a i))
      (4 * (μ.real (⋃ i, C i)ᶜ + ∑ i, ‖(∫ y in C i, χ y ∂μ) - a i‖)) := by
  apply partitionVariationLE_of_bound
  intro s hs
  have h := norm_cell_remainder hu hi hn Finset.univ (fun i _ => hc i)
    (fun _ _ _ _ hij => hd hij) (fun i _ => hw i) hs
  simp only [Finset.mem_univ,iUnion_true] at h
  rw [VectorMeasure.sub_apply,complexMeasure_sum_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h ?_)
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    norm_atomMeasure_sub_le _ _ _ hs)

theorem isBigO_cell_errors {J : ℕ → Type*} [∀ v, Fintype (J v)]
    {a r : ℕ → ℝ} {b : ∀ v, J v → ℝ} {N : ℕ} {D : ℝ}
    (hN : ∀ v, Fintype.card (J v) ≤ N)
    (ha : a =O[atTop] r)
    (hD : 0 ≤ D) (hb : ∀ᶠ v in atTop, ∀ j, ‖b v j‖ ≤ D * ‖r v‖) :
    (fun v => 4 * (a v + ∑ j, b v j)) =O[atTop] r := by
  have hs : (fun v => ∑ j, b v j) =O[atTop] r := by
    refine IsBigO.of_bound (N * D) ?_
    filter_upwards [hb] with v hv
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hv j).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN v)) (mul_nonneg hD (norm_nonneg _))
  exact (ha.add hs).const_mul_left _

end Manin
