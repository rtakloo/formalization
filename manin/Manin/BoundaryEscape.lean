import Manin.TranslationRanges

/-! §4, p. 29. Every boundary pairing escapes on the deep filter if
the chosen boundary classes are nonzero effective classes. -/

namespace Manin

open Filter Set

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {C : Set E} {r : ℕ}

/-- In the boundary chart the filter used in the unramified volume
limit is the usual coordinatewise filter at infinity. -/
theorem tendsto_boundary_atTop
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin r → ℝ) × Z)) {d : Fin r → E}
    (he : ∀ t j, (e t).1 j = t (d j)) (hd : ∀ j, d j ∈ C ∧ d j ≠ 0) :
    Tendsto (fun t => (e t).1) (deepFilter C) atTop := by
  have h := tendsto_deepFilter_iff.mp (tendsto_id (x := deepFilter C))
  refine tendsto_atTop.mpr fun b => ?_
  change ∀ᶠ t in deepFilter C, ∀ j, b j ≤ (e t).1 j
  rw [eventually_all]
  intro j
  have hv := h (d j) (hd j).1 (hd j).2
  filter_upwards [hv.eventually (eventually_ge_atTop (b j))] with t ht
  rw [he]
  exact ht

end Manin
