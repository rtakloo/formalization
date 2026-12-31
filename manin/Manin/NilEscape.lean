import Manin.TranslationRanges

/-! Corollary 6.4. Order the space of functionals by their values on
the boundary coordinates. Every nonzero effective boundary class
escapes along the full filter of §4. -/
namespace Manin
open Filter Set

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    {C : Set E} (e : (E →L[ℝ] ℝ) ≃L[ℝ] (I → ℝ)) {d : I → E}

theorem nil_deep_escape (he : ∀ t i, e t i = t (d i))
    (hd : ∀ i, d i ∈ C ∧ d i ≠ 0) :
    Tendsto id (deepFilter C) (@atTop _ (Preorder.lift e)) := by
  letI : Preorder (E →L[ℝ] ℝ) := Preorder.lift e
  have h := tendsto_deepFilter_iff.mp (tendsto_id (x := deepFilter C))
  refine tendsto_atTop.mpr fun b => ?_
  change ∀ᶠ t in deepFilter C, ∀ i, e b i ≤ e t i
  rw [eventually_all]
  intro i
  filter_upwards [(h _ (hd i).1 (hd i).2).eventually_ge_atTop (e b i)] with t ht
  rw [he t]
  exact ht

theorem nil_compact_escape (he : ∀ t i, e t i = t (d i))
    (hd : ∀ i, d i ∈ C ∧ d i ≠ 0) {J : Set (E →L[ℝ] ℝ)}
    (hJ : IsCompact J) (hs : J ⊆ interior (dualRegion C)) :
    Tendsto (fun p : ℝ × J => Real.log p.1 • (p.2 : E →L[ℝ] ℝ))
      (atTop ×ˢ (⊤ : Filter J)) (@atTop _ (Preorder.lift e)) :=
  (nil_deep_escape e he hd).comp (tendsto_deepFilter_of_compact hJ hs)

end Manin
