import HilbertWWOrbitals

/-! §§24–25. Partition arbitrary finite subsums, before any infinite
rearrangement. Only the support needs a product separation bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Real Finset
variable {V α : Type} [Fintype V] [DecidableEq V]

def dyadic (x : ℝ) := ⌈logb 2 x⌉

theorem dyadic_box {x : ℝ} (h : 0 < x) :
    x ≤ side (dyadic x) ∧ side (dyadic x) ≤ 2*x := by
  refine ⟨(logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) h).mp (Int.le_ceil _),?_⟩
  unfold side dyadic
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Int.ceil_lt_add_one (logb 2 x)).le).trans_eq ?_
  rw [rpow_add_one (by norm_num),rpow_logb (by norm_num) (by norm_num) h,mul_comm]

def totalCost (d : ℕ) (C M e : ℝ) :=
  (2^d+1)*C*M^(3/2-e:ℝ) * (∑' n, profile e n)^d

theorem absolute_cells (v : V) (X : α → V → ℝ) (f : α → ℝ)
    {M C e : ℝ} (hm : 0 < M) (hc : 0 ≤ C) (he : 0 < e) (hu : e < 1/2)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, f x ≠ 0 → ∀ j, 0 < X x j)
    (sep : ∀ x, f x ≠ 0 → ∀ y, f y ≠ 0 → x ≠ y → 1/M ≤ ∏ j, |X x j-X y j|)
    (low : ∀ x, f x ≠ 0 → 1/M ≤ ∏ j, |X x j|)
    (bound : ∀ x, f x ≠ 0 → ∀ a : V → ℤ, (∀ j, X x j ≤ side (a j) ∧
      side (a j) ≤ 2*X x j) → f x ≤ C * ∏ j, min 1 (side (a j)^(-3/2:ℝ))) :
    Summable f ∧ ∑' x, f x ≤ totalCost (Fintype.card V) C M e := by
  classical
  let z := fun x j => dyadic (X x j)
  have h (s : Finset α) : ∑ x ∈ s, f x ≤ totalCost (Fintype.card V) C M e := by
    let t := s.filter (fun x => f x ≠ 0)
    have hs : ∑ x ∈ t, f x = ∑ x ∈ s, f x :=
      sum_subset (filter_subset _ _) fun x hx h => by simpa [t,hx] using h
    rw [← hs,← sum_fiberwise_of_maps_to (g := z) (t := t.image z)
      (fun _ h => mem_image_of_mem _ h) f]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (shell_bound he hu (t.image z))
      (by positivity : 0 ≤ (2^Fintype.card V+1)*C*M^(3/2-e:ℝ)))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    let u := t.filter (fun x => z x = a)
    have nz (x) (hx : x ∈ u) := (mem_filter.mp (mem_filter.mp hx).1).2
    have box (x) (hx : x ∈ u) (j) : X x j ≤ side (a j) ∧ side (a j) ≤ 2*X x j := by
      rw [← (mem_filter.mp hx).2]
      exact dyadic_box (hp x (nz x hx) j)
    have H := cell_bound v u X a (fun x => (f x : ℂ)) hm hc hu
      (fun x hx j => by rw [abs_of_pos (hp x (nz x hx) j)]; exact (box x hx j).1)
      (fun x hx y hy => sep x (nz x hx) y (nz y hy)) (fun x hx => low x (nz x hx))
      (fun x hx => by simpa [abs_of_nonneg (hn x)] using bound x (nz x hx) a (box x hx))
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sum_nonneg fun x _ => hn x)] at H
    exact H
  have hs := summable_of_sum_le hn h
  exact ⟨hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall h)⟩

end QuadraticTwists.Hilbert.Boxes
