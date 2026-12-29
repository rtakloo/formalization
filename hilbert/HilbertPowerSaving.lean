import HilbertLocalPoisson

/-! §27 (27.10). Use the prescribed enlargement and retain the inverse
covolume inside the Jacobian factor R. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open Finset Real
variable {V α : Type*} [Fintype V] {L C : V → ℝ} {b : ℕ}

theorem poisson_saving [DecidableEq V] (v : V) (a : ∀ j, LocalAxis (L j) (C j) b)
    (W : V → ℝ) (X : α → V → ℝ) (total : ℂ) {R K τ B c : ℝ}
    (hr : 0 ≤ R) (hk : 1 ≤ K) (hc : 0 < c) (hC : ∀ j, 0 ≤ C j)
    (hw : ∀ j, 0 < W j) (hl : ∀ j, 1 ≤ L j) (hb : Fintype.card V+1 ≤ b)
    (cap : K^τ * (∏ j, L j) ≤ ∏ j, W j)
    (small : 1 < c*K^(τ/2:ℝ)) (order : B ≤ τ/(2*Fintype.card V) * b)
    (sep : ∀ x y, x ≠ y → c ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x, c ≤ ∏ j, |X x j|)
    (eq : total = (R:ℂ) * (∏ j, localCoeff (a j) 0) +
      ∑' x, (R:ℂ) * ∏ j, localCoeff (a j) (X x j * W j)) :
    ‖total‖ ≤ R*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card V+1) * (R*(∏ j, C j)*K^(-B)) := by
  have kp := zero_lt_one.trans_le hk
  let D := K^(τ/(2*Fintype.card V):ℝ)
  have dp : 0 < D := by unfold D; positivity
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
  have he : D^Fintype.card V = K^(τ/2:ℝ) := by
    unfold D
    rw [← rpow_mul_natCast kp.le]
    congr 1
    field_simp
    ring
  have hp := prod_pos (s := univ) (f := L) fun i _ => zero_lt_one.trans_le (hl i)
  have hcap : D^Fintype.card V * (∏ j, L j) < c * ∏ j, W j := by
    rw [he]
    have hx := mul_lt_mul_of_pos_right small
      (show 0 < K^(τ/2:ℝ)*(∏ j, L j) by positivity)
    rw [one_mul,← mul_assoc,mul_assoc c,← rpow_add kp,show τ/2+τ/2 = τ by ring,
      mul_assoc] at hx
    exact hx.trans_le (mul_le_mul_of_nonneg_left cap hc.le)
  apply (local_poisson v a W X total hr dp hc hC hw hl hb hcap sep hn eq).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rpow_neg kp.le,← div_eq_mul_inv]
  have hprod := prod_nonneg (s := univ) (f := C) fun j _ => hC j
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  unfold D
  rw [← rpow_mul_natCast kp.le]
  exact rpow_le_rpow_of_exponent_le hk order

theorem choose_order (d : ℕ) (hd : 0 < d) {τ : ℝ} (ht : 0 < τ) (B : ℝ) :
    ∃ b : ℕ, d+1 ≤ b ∧ B ≤ τ/(2*d)*b := by
  let a := τ/(2*d)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max (d+1) ⌈B/a⌉₊,le_max_left _ _,?_⟩
  rw [mul_comm,← div_le_iff₀ ha]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

end QuadraticTwists.Hilbert.Oscillation
