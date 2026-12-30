import Mathlib.MeasureTheory.Measure.Restrict

/-! §3. Glue compatible measures on an increasing sequence of measurable
cylinders by taking the sum of their restrictions to disjoint shells. -/

namespace Manin

open MeasureTheory Set

variable {Y : Type*} [MeasurableSpace Y] {E : ℕ → Set Y} {ν : ℕ → Measure Y}

/-- The glued measure is carried by the union, which need not be the whole space. -/
theorem exists_measure_of_exhaustion (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hs : ∀ n, (ν n).restrict (E n) = ν n)
    (hc : ∀ n, (ν (n+1)).restrict (E n) = ν n) :
    ∃ μ : Measure Y, (∀ n, μ.restrict (E n) = ν n) ∧ μ.restrict (⋃ n, E n) = μ := by
  have hres {n m : ℕ} (h : n ≤ m) : (ν m).restrict (E n) = ν n := by
    induction m, h using Nat.le_induction with
    | base => exact hs n
    | succ m h ih =>
      rw [← Measure.restrict_restrict_of_subset (hmono h), hc, ih]
  have hcommon {n m : ℕ} {s : Set Y} (hn : s ⊆ E n) (hm : s ⊆ E m) :
      (ν n).restrict s = (ν m).restrict s := by
    rcases le_total n m with h | h
    · exact Measure.restrict_congr_mono hn ((hs n).trans (hres h).symm)
    · exact Measure.restrict_congr_mono hm ((hres h).trans (hs m).symm)
  let μ := Measure.sum fun m => (ν m).restrict (disjointed E m)
  refine ⟨μ.restrict (⋃ n, E n), ?_, Measure.restrict_restrict_of_subset Subset.rfl⟩
  intro n
  rw [Measure.restrict_restrict_of_subset (subset_iUnion E n)]
  calc
    μ.restrict (E n) =
        (Measure.sum fun m => (ν n).restrict (disjointed E m)).restrict (E n) := by
      unfold μ
      rw [Measure.restrict_sum _ (hE n), Measure.restrict_sum _ (hE n)]
      apply congrArg Measure.sum
      funext m
      rw [Measure.restrict_restrict (hE n), Measure.restrict_restrict (hE n)]
      exact hcommon (inter_subset_right.trans (disjointed_subset E m)) inter_subset_left
    _ = ν n := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed E) (MeasurableSet.disjointed hE),
        iUnion_disjointed, Measure.restrict_restrict_of_subset (subset_iUnion E n), hs]

/-- The support condition on the union fixes the measure on its complement. -/
theorem existsUnique_measure_of_exhaustion (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hs : ∀ n, (ν n).restrict (E n) = ν n)
    (hc : ∀ n, (ν (n+1)).restrict (E n) = ν n) :
    ∃! μ : Measure Y, (∀ n, μ.restrict (E n) = ν n) ∧ μ.restrict (⋃ n, E n) = μ := by
  obtain ⟨μ, hμ, hU⟩ := exists_measure_of_exhaustion hE hmono hs hc
  refine ⟨μ, ⟨hμ, hU⟩, ?_⟩
  rintro μ' ⟨hμ', hU'⟩
  rw [← hU', ← hU]
  exact Measure.restrict_iUnion_congr.mpr fun n => (hμ' n).trans (hμ n).symm

end Manin
