import Manin.ContactError

/-! §3, Lemma 3.2. A measurable disjoint family of cells contributes
one atom per cell when the height is constant on it. The entire omitted
part is controlled by its positive mass, independently of the test set. -/

namespace Manin
open MeasureTheory Set

variable {Y W ι : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure Y} [IsFiniteMeasure μ] {u : Y → W} {χ : Y → ℂ}
    {C : ι → Set Y} {w : ι → W}

omit [IsFiniteMeasure μ] in
theorem cell_integral_atom {B : Set Y} (hB : MeasurableSet B)
    {x : W} (hx : ∀ y ∈ B, u y = x) {s : Set W} (hs : MeasurableSet s) :
    (∫ y in B, χ y * s.indicator (fun _ => (1 : ℂ)) (u y) ∂μ) =
      atomMeasure x (∫ y in B, χ y ∂μ) s := by
  rw [atomMeasure_apply _ _ hs]
  by_cases h : x ∈ s
  · rw [indicator_of_mem h]
    refine setIntegral_congr_fun hB fun y hy => ?_
    simp [hx y hy,h]
  · rw [indicator_of_not_mem h]
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℂ)) hB ?_).trans (integral_zero _ _)
    intro y hy
    simp [hx y hy,h]

theorem norm_cell_remainder (hu : Measurable u) (hi : Integrable χ μ)
    (hn : ∀ y, ‖χ y‖ ≤ 1) (T : Finset ι)
    (hc : ∀ i ∈ T, MeasurableSet (C i))
    (hd : Set.Pairwise (↑T) (fun i j => Disjoint (C i) (C j)))
    (hw : ∀ i ∈ T, ∀ y ∈ C i, u y = w i)
    {s : Set W} (hs : MeasurableSet s) :
    ‖boxMeasure μ u χ s - ∑ i ∈ T, atomMeasure (w i) (∫ y in C i, χ y ∂μ) s‖ ≤
      μ.real (⋃ i ∈ T, C i)ᶜ := by
  let f (y : Y) := χ y * s.indicator (fun _ => (1 : ℂ)) (u y)
  have hf : Integrable f μ := by
    refine (hi.indicator (hu hs)).congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : u y ∈ s <;> simp [f,Set.indicator,hy]
  have hb : MeasurableSet (⋃ i ∈ T, C i) := T.measurableSet_biUnion hc
  have he : (∫ y in ⋃ i ∈ T, C i, f y ∂μ) =
      ∑ i ∈ T, atomMeasure (w i) (∫ y in C i, χ y ∂μ) s := by
    rw [integral_finset_biUnion T hc hd (fun _ _ => hf.integrableOn)]
    exact Finset.sum_congr rfl fun i h => cell_integral_atom (hc i h) (hw i h) hs
  rw [boxMeasure_apply hu hi hs,← he,← integral_add_compl hb hf,add_sub_cancel_left]
  simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const (f := f)
    (measure_lt_top μ (⋃ i ∈ T, C i)ᶜ) (C := 1) (fun y _ => by
      by_cases hy : u y ∈ s <;> simp [f,hy,hn y])

end Manin
