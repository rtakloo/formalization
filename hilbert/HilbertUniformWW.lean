import HilbertAbsoluteWW

/-! §25. Quantitative open-cell estimate before spectral identification.
The constant is independent of K, m, the relative sizes of the kᵥ and
the set of supported orbits. The loss on m cancels. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset Boxes
variable {V α : Type} [Fintype V] [DecidableEq V]

def wwCost (d : ℕ) (C b e : ℝ) := totalCost d (C*archCost^d) b e

set_option maxHeartbeats 600000 in
theorem uniform_open (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) {K m b C e : ℝ}
    (weight : ∏ j, ((n j:ℝ)+1) = K) (hk : 0 < K) (hm : 0 < m)
    (hb : 0 < b) (hc : 0 ≤ C) (he : 0 < e) (hu : e < 1/2)
    (t : α → V → ℝ) (g f : α → ℂ)
    (ht : ∀ x, f x ≠ 0 → ∀ j, 0 < t x j)
    (sep : ∀ x, f x ≠ 0 → ∀ y, f y ≠ 0 → x ≠ y → 1/(b*m) ≤ ∏ j, |t x j-t y j|)
    (low : ∀ x, f x ≠ 0 → 1/(b*m) ≤ ∏ j, |t x j|)
    (eg : ∀ x, f x ≠ 0 → f x = g x * ∏ j, realFactor (n j) (1/√(t x j)))
    (hg : ∀ x, f x ≠ 0 → ‖g x‖ ≤ C*m^e*(∏ j, √(t x j))) :
    Summable (fun x => ‖f x‖) ∧
    ‖∑' x, f x‖ ≤ wwCost (Fintype.card V) C b e * K^(-3+2*e:ℝ)*m^(3/2:ℝ) := by
  let X := fun x j => ((n j:ℝ)+1)^2*t x j
  have ha : 0 < archCost := by unfold archCost; positivity
  have hh : Summable (fun x => ‖f x‖) ∧ ∑' x, ‖f x‖ ≤
      totalCost (Fintype.card V) (C*m^e*archCost^Fintype.card V) (b*m/K^2) e := by
    refine absolute_cells v X _ (by positivity) (by positivity) he hu
      (fun _ => norm_nonneg _) ?_ ?_ ?_ ?_
    · intro x h j
      exact mul_pos (by positivity) (ht x (norm_ne_zero_iff.mp h) j)
    · intro x hx y hy h
      simpa only [X,mul_sub] using scale_separation _ (fun j => t x j-t y j) weight
        (sep x (norm_ne_zero_iff.mp hx) y (norm_ne_zero_iff.mp hy) h)
    · exact fun x hx => scale_separation _ _ weight (low x (norm_ne_zero_iff.mp hx))
    intro x hx a box
    have h := norm_ne_zero_iff.mp hx
    have hr (j) : 0 < 1/√(t x j) := by have := ht x h j; positivity
    rw [eg x h,norm_mul,norm_prod]
    refine (mul_le_mul_of_nonneg_right (hg x h) (prod_nonneg fun _ _ => norm_nonneg _ :
      0 ≤ ∏ j, ‖realFactor (n j) (1/√(t x j))‖)).trans ?_
    rw [mul_assoc (C*m^e),← prod_mul_distrib,mul_assoc (C*m^e),
      ← card_univ,← prod_const,← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ => mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) ?_) (by positivity)
    intro j _
    rw [factor_norm hf _ (by have := hn j; omega) (hr j),← mul_div_assoc,mul_one]
    have hj' := hj (n j) _ (hr j)
    exact arch_factor (hn j) (ht x h j) (side_pos _) (by
      simpa only [X,mul_assoc] using (box j).2) _ hj'.1
      (by simpa only [← mul_div_assoc,mul_one] using hj'.2)
  refine ⟨hh.1,(norm_tsum_le_tsum_norm hh.1).trans (hh.2.trans_eq ?_)⟩
  unfold wwCost totalCost
  linear_combination (2^Fintype.card V+1)*C*archCost^Fintype.card V*
    (∑' n, profile e n)^Fintype.card V * ww_scale (e:=e) hb hm hk

end QuadraticTwists.Hilbert.Hecke
