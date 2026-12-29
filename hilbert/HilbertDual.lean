import HilbertBoxes

/-! §27, nonzero frequencies in (27.10). B is the vector of enlarged
bandwidths. All estimates depend on its product, without aspect constraints. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Finset Filter
variable {V α : Type*} [Fintype V] [DecidableEq V]
  {X : α → V → ℝ} {B : V → ℝ} {c : ℝ}

def inside (X : α → V → ℝ) (B : V → ℝ) (n : ℕ) (x : α) :=
  ∀ j, |X x j| ≤ 2^n * B j

theorem outer_count (v : V) (s : Finset α) (n : ℕ)
    (hc : 0 < c) (hb : ∀ j, 0 < B j) (hv : ∏ j, B j < c)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c ≤ ∏ j, |X x j-X y j|)
    (box : ∀ x ∈ s, inside X B (n+1) x) :
    (s.card : ℝ) ≤ (4^(Fintype.card V)+1) * ((2:ℝ)^n)^Fintype.card V := by
  let a := fun j => -(2^(n+1)*B j)
  let l := fun j => (4*2^n)*B j
  have hl (j) : 0 ≤ l j := by unfold l; have := hb j; positivity
  have h := count s X a l v hc hl (fun x hx j => by
    have h := abs_le.mp (box x hx j)
    exact ⟨h.1, by unfold a l; rw [pow_succ] at h ⊢; linarith⟩) sep
  have hp : 0 ≤ ∏ j, l j := prod_nonneg fun j _ => hl j
  have H := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add, Nat.cast_one] at H
  refine H.trans ((add_le_add_right (Nat.floor_le (div_nonneg hp hc.le)) 1).trans ?_)
  have he : (∏ j, l j)/c ≤ (4*2^n)^Fintype.card V := by
    unfold l
    rw [prod_mul_distrib, prod_const, card_univ, div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hv.le (by positivity)
  rw [mul_pow] at he
  rw [add_mul,one_mul]
  exact add_le_add he (one_le_pow₀ (one_le_pow₀ (by norm_num)))

/-- An arbitrary finite subset of the nonzero dual points. Per-coordinate
integration by parts must supply decay outside each enlarged box. -/
theorem finite_tail (v : V) (s : Finset α) (f : α → ℝ) {A : ℝ}
    (hc : 0 < c) (hb : ∀ j, 0 < B j) (hv : ∏ j, B j < c) (ha : 0 ≤ A)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x ∈ s, c ≤ ∏ j, |X x j|)
    (decay : ∀ n : ℕ, ∀ x ∈ s, ¬inside X B n x →
      f x ≤ A / ((2:ℝ)^n)^(Fintype.card V+1)) :
    ∑ x ∈ s, f x ≤ 2 * ((4:ℝ)^Fintype.card V+1) * A := by
  classical
  let D := (4:ℝ)^Fintype.card V+1
  have hd : 0 < D := by unfold D; positivity
  have ev : ∀ᶠ n : ℕ in atTop, ∀ x : ↥s, inside X B n x.val := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro j
    exact ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_ge_atTop (|X x.val j|/B j))).mono fun n h => (div_le_iff₀ (hb j)).mp h
  obtain ⟨N,hN⟩ := ev.exists
  suffices h : ∀ n, ∀ t : Finset α, t ⊆ s → (∀ x ∈ t, inside X B n x) →
      ∑ x ∈ t, f x ≤ 2*D*A*(1-1/2^n) by
    exact (h N s (Subset.refl _) (fun x hx => hN ⟨x,hx⟩)).trans
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  intro n
  induction n with
  | zero =>
    intro t ht hbox
    have he : t = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      obtain ⟨j,_,hj⟩ := no_dual univ (X x) B (hn x (ht hx)) hv
      exact (not_lt_of_ge (by simpa using hbox x hx j)) hj
    simp [he]
  | succ n ih =>
    intro t ht hbox
    let u := t.filter fun x => ¬inside X B n x
    have hu : u ⊆ t := filter_subset _ _
    have cnt := outer_count v u n hc hb hv
      (fun x hx y hy => sep x (ht (hu hx)) y (ht (hu hy))) (fun x hx => hbox x (hu hx))
    have shell : ∑ x ∈ u, f x ≤ D*A/2^n := by
      calc
        _ ≤ ∑ _x ∈ u, A / ((2:ℝ)^n)^(Fintype.card V+1) :=
          sum_le_sum fun x hx => decay n x (ht (hu hx)) (mem_filter.mp hx).2
        _ = _ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ D*(2^n)^Fintype.card V * (A/(2^n)^(Fintype.card V+1)) :=
          mul_le_mul_of_nonneg_right cnt (by positivity)
        _ = _ := by rw [pow_succ]; field_simp; ring
    rw [← sum_filter_add_sum_filter_not t (inside X B n) f]
    refine (add_le_add (ih _ ((filter_subset _ _).trans ht)
      (fun x hx => (mem_filter.mp hx).2)) shell).trans_eq ?_
    rw [pow_succ]; field_simp; ring

/-- Absolute convergence and an explicit bound over all nonzero frequencies.
Take α to be the subtype of nonzero elements of the trace dual. -/
theorem dual_tail (v : V) (f : α → ℂ) {A : ℝ}
    (hc : 0 < c) (hb : ∀ j, 0 < B j) (hv : ∏ j, B j < c) (ha : 0 ≤ A)
    (sep : ∀ x y, x ≠ y → c ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x, c ≤ ∏ j, |X x j|)
    (decay : ∀ n : ℕ, ∀ x, ¬inside X B n x →
      ‖f x‖ ≤ A / ((2:ℝ)^n)^(Fintype.card V+1)) :
    Summable (fun x => ‖f x‖) ∧ ‖∑' x, f x‖ ≤ 2 * ((4:ℝ)^Fintype.card V+1) * A := by
  have bound (s : Finset α) := finite_tail v s (fun x => ‖f x‖) hc hb hv ha
    (fun x _ y _ => sep x y) (fun x _ => hn x) (fun n x _ => decay n x)
  have hs := summable_of_sum_le (fun x => norm_nonneg (f x)) bound
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans
    (le_of_tendsto hs.hasSum (Eventually.of_forall bound))⟩

end QuadraticTwists.Hilbert.Boxes
