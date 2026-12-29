import HilbertDual

/-! §27 (27.10). D is the enlargement K^(τ/(2d)), L the local bandwidth
max(1,ℓ), and W the local side lengths V_v. The Fourier coefficient bound
is needed in just one coordinate at a time. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Finset
variable {V α : Type*} [Fintype V]

theorem bandwidth_product (W L : V → ℝ) (D : ℝ) :
    (∏ j, D * L j / W j) = D^Fintype.card V * (∏ j, L j)/(∏ j, W j) := by
  rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ]

/-- A frequency outside the enlarged box gives a gain in one coordinate.
The inputs are the scaled derivative estimates after b integrations by parts. -/
theorem frequency_decay (W L : V → ℝ) (X : α → V → ℝ) (f : α → ℂ)
    {D A : ℝ} {b : ℕ} (hd : 0 < D) (ha : 0 ≤ A)
    (hw : ∀ j, 0 < W j) (hl : ∀ j, 0 < L j) (hb : Fintype.card V+1 ≤ b)
    (h : ∀ x j, ‖f x‖ * (|X x j| * W j)^b ≤ A * L j^b)
    (n : ℕ) (x : α) (hout : ¬inside X (fun j => D * L j / W j) n x) :
    ‖f x‖ ≤ A / D^b / ((2:ℝ)^n)^(Fintype.card V+1) := by
  unfold inside at hout
  push_neg at hout
  obtain ⟨j,hj⟩ := hout
  rw [← mul_div_assoc, div_lt_iff₀ (hw j), ← mul_assoc] at hj
  have hj' := hl j
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj.le b)
    (norm_nonneg (f x))).trans (h x j)
  rw [mul_pow, ← mul_assoc] at he
  have hu := le_of_mul_le_mul_right he (pow_pos hj' b)
  apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ A / D^b)
    (by positivity : 0 < ((2:ℝ)^n)^(Fintype.card V+1))
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hb)).trans'
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
  exact hu

/-- Poisson bound with explicit constants. α indexes the nonzero dual points.
The pointwise derivative and zero-mode estimates, and the Poisson identity
itself, remain inputs. No shell count or absolute convergence is assumed. -/
theorem poisson_bound [DecidableEq V] (v : V) (W L : V → ℝ) (X : α → V → ℝ) (f : α → ℂ)
    (total zero : ℂ) {D A c : ℝ} {b : ℕ}
    (hd : 0 < D) (ha : 0 ≤ A) (hc : 0 < c)
    (hw : ∀ j, 0 < W j) (hl : ∀ j, 0 < L j) (hb : Fintype.card V+1 ≤ b)
    (cap : D^Fintype.card V * (∏ j, L j) < c * ∏ j, W j)
    (sep : ∀ x y, x ≠ y → c ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x, c ≤ ∏ j, |X x j|)
    (h : ∀ x j, ‖f x‖ * (|X x j| * W j)^b ≤ A * L j^b)
    (hz : ‖zero‖ ≤ A/(∏ j, L j)) (eq : total = zero + ∑' x, f x) :
    Summable (fun x => ‖f x‖) ∧
    ‖total‖ ≤ A/(∏ j, L j) + 2 * ((4:ℝ)^Fintype.card V+1) * (A/D^b) := by
  have hv : (∏ j, D * L j / W j) < c := by
    rw [bandwidth_product, div_lt_iff₀ (prod_pos fun j _ => hw j)]
    exact cap
  obtain ⟨hs,ht⟩ := dual_tail v f hc (fun j => div_pos (mul_pos hd (hl j)) (hw j))
    hv (by positivity : 0 ≤ A/D^b) sep hn (frequency_decay W L X f hd ha hw hl hb h)
  rw [eq]
  exact ⟨hs, (norm_add_le _ _).trans (add_le_add hz ht)⟩

end QuadraticTwists.Hilbert.Boxes
