import HilbertMixedBoxDecay
import HilbertMixedBoxCount

/-! §25. Bound arbitrary finite subsums by grouping the nonzero
terms into centered boxes. Both signs are admitted at every place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset

def mixedCellsCost (d : ℕ) (C M e p : ℝ) :=
  (2^d+1)*(C*4^d)*M^p * (∑' i, mixedGeo (p+(e-2)) i)^d

theorem mixed_cells_sum {V α : Type} [Fintype V] [DecidableEq V]
    (v : V) (X : α → V → ℝ) (f : α → ℝ) {M C e p : ℝ}
    (hm : 0 < M) (hc : 0 ≤ C) (he : 0 ≤ e) (hp : 1 ≤ p) (hu : p+e < 2)
    (hn : ∀ x, 0 ≤ f x)
    (sep : ∀ x, f x ≠ 0 → ∀ y, f y ≠ 0 → x ≠ y → 1/M ≤ ∏ j, |X x j-X y j|)
    (low : ∀ x, f x ≠ 0 → 1/M ≤ ∏ j, |X x j|)
    (bound : ∀ x, f x ≠ 0 → f x ≤ C * ∏ j, (max 1 |X x j|)^(e-2)) :
    Summable f ∧ ∑' x, f x ≤ mixedCellsCost (Fintype.card V) C M e p := by
  classical
  let z := fun x j => mixedIndex (X x j)
  have h (s : Finset α) : ∑ x ∈ s, f x ≤ mixedCellsCost (Fintype.card V) C M e p := by
    let t := s.filter (fun x => f x ≠ 0)
    have hs : ∑ x ∈ t, f x = ∑ x ∈ s, f x :=
      sum_subset (filter_subset _ _) fun x hx h => by simpa [t,hx] using h
    rw [← hs,← sum_fiberwise_of_maps_to (g := z) (t := t.image z)
      (fun _ h => mem_image_of_mem _ h) f]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mixed_geo_boxes (by linarith : p+(e-2) < 0) (t.image z))
      (by positivity : 0 ≤ (2^Fintype.card V+1)*(C*4^Fintype.card V)*M^p))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    let u := t.filter (fun x => z x = a)
    have nz (x) (hx : x ∈ u) := (mem_filter.mp (mem_filter.mp hx).1).2
    have box (x) (hx : x ∈ u) (j) : |X x j| ≤ (2:ℝ)^a j := by
      rw [← (mem_filter.mp hx).2]
      exact (le_max_right _ _).trans (mixed_index_box (X x j)).1
    refine mixed_box_count v u X a f (e := e) hm (by positivity) hp box
      (fun x hx y hy => sep x (nz x hx) y (nz y hy)) (fun x hx => low x (nz x hx)) ?_
    intro x hx
    rw [← (mem_filter.mp hx).2,mul_assoc]
    exact (bound x (nz x hx)).trans
      (mul_le_mul_of_nonneg_left (mixed_box_decay (X x) he (by linarith)) hc)
  have hs := summable_of_sum_le hn h
  exact ⟨hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall h)⟩

end QuadraticTwists.Hilbert.Hecke
