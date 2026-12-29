import QuadraticTwists.Hilbert

/-! Section 27. Count in translated closed boxes by slicing one coordinate.
The same result applies to the lattice and its trace dual with their respective
norm separation constants. Other edges may be arbitrarily short or zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Finset
variable {V α : Type*} [Fintype V] [DecidableEq V]

theorem box_distance {x y a l : ℝ} (hx : x ∈ Set.Icc a (a+l))
    (hy : y ∈ Set.Icc a (a+l)) : |x-y| ≤ l := by
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩

theorem floor_collision {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x-y| < 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  rw [h] at h1 h2
  exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one y], by linarith [Nat.floor_le hy]⟩

/-- Volume bound with constant 1/c. The points may have arbitrary labels. -/
theorem count (s : Finset α) (X : α → V → ℝ) (a l : V → ℝ) (v : V)
    {c : ℝ} (hc : 0 < c) (hl : ∀ j, 0 ≤ l j)
    (box : ∀ x ∈ s, ∀ j, X x j ∈ Set.Icc (a j) (a j+l j))
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c ≤ ∏ j, |X x j-X y j|) :
    s.card ≤ ⌊(∏ j, l j)/c⌋₊ + 1 := by
  let r := univ.erase v
  let L := ∏ j ∈ r, l j
  have hL : 0 ≤ L := prod_nonneg fun j _ => hl j
  let f := fun x => (X x v - a v)*L/c
  have hf (x) (hx : x ∈ s) : 0 ≤ f x :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (box x hx v).1) hL) hc.le
  have hv : l v * L = ∏ j, l j := mul_prod_erase _ _ (mem_univ v)
  rw [← card_range (⌊(∏ j, l j)/c⌋₊ + 1)]
  refine card_le_card_of_injOn (fun x => ⌊f x⌋₊) ?_ ?_
  · intro x hx
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [← hv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [(box x hx v).2] : X x v - a v ≤ l v) hL) hc.le
  intro x hx y hy he
  by_contra hne
  have hdist := sep x hx y hy hne
  rw [← mul_prod_erase _ _ (mem_univ v)] at hdist
  have hprod : (∏ j ∈ r, |X x j-X y j|) ≤ L :=
    prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => box_distance (box x hx j) (box y hy j)
  have hbig := hdist.trans (mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
  have hsmall := floor_collision (hf x hx) (hf y hy) he
  unfold f at hsmall
  rw [← sub_div, ← sub_mul, sub_sub_sub_cancel_right, abs_div, abs_mul,
    abs_of_nonneg hL, abs_of_pos hc, div_lt_iff₀ hc, one_mul] at hsmall
  exact (not_lt_of_ge hbig) hsmall

variable [AddCommGroup α]

/-- A product bound for nonzero elements suffices, even before one knows
the intersection is finite. -/
theorem lattice_count (X : V → α →+ ℝ) (a l : V → ℝ) (v : V)
    {c : ℝ} (hc : 0 < c) (hl : ∀ j, 0 ≤ l j)
    (norm : ∀ z : α, z ≠ 0 → c ≤ ∏ j, |X j z|) :
    ∃ s : Finset α, (∀ x, x ∈ s ↔ ∀ j, X j x ∈ Set.Icc (a j) (a j+l j)) ∧
      s.card ≤ ⌊(∏ j, l j)/c⌋₊ + 1 := by
  classical
  let S := {x : α | ∀ j, X j x ∈ Set.Icc (a j) (a j+l j)}
  have bound (t : Finset α) (ht : (t : Set α) ⊆ S) : t.card ≤ ⌊(∏ j, l j)/c⌋₊ + 1 := by
    refine count t (fun x j => X j x) a l v hc hl (fun _ hx => ht hx) ?_
    intro x _ y _ hxy
    simpa only [map_sub] using norm (x-y) (sub_ne_zero.mpr hxy)
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨t,ht,htc⟩ := Set.Infinite.exists_subset_card_eq hi (⌊(∏ j, l j)/c⌋₊ + 2)
    have h := bound t ht
    omega
  exact ⟨hf.toFinset, fun x => hf.mem_toFinset, bound _ (by simp)⟩

omit [Fintype V] [DecidableEq V] in
/-- Given a populated translate, differencing against one of its points
gives at least as many lattice points in the centered box of twice the width. -/
theorem recenter (X : V → α →+ ℝ) (a l : V → ℝ) (s t : Finset α)
    (hs : ∀ x ∈ s, ∀ j, X j x ∈ Set.Icc (a j) (a j+l j))
    (ht : ∀ z, (∀ j, |X j z| ≤ l j) → z ∈ t) : s.card ≤ t.card := by
  by_cases h : s.Nonempty
  · obtain ⟨y,hy⟩ := h
    refine card_le_card_of_injOn (fun x => x-y) ?_ ?_
    · intro x hx
      apply ht
      intro j
      rw [map_sub]
      exact box_distance (hs x hx j) (hs y hy j)
    · intro x _ z _ he
      exact sub_left_injective he
  · simp [not_nonempty_iff_eq_empty.mp h]

end QuadraticTwists.Hilbert.Boxes
