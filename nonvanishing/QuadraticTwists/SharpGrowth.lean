import QuadraticTwists.SharpCost
import QuadraticTwists.Cost

/-! # Uniform subpower growth of the sharp coefficients in §10

Apply Rankin's trick before summing the absolute values in a row of
the inverse tensor.  Both possible local row sums have the same upper
bound.  This proves the power estimate directly without using the
sharper logarithmic Euler product estimate.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree Filter Topology Real Finset

/-- One factor after replacing the cutoff by (X/d)^s. -/
def discounted (p s : ℝ) (a b : Bool) :=
  |Squarefree.inv p a b| / (if b then p else 1)^s

theorem discounted_nonneg {p : ℝ} (hp : 1 < p) (s : ℝ) (a b : Bool) :
    0 ≤ discounted p s a b := by
  have h := zero_lt_one.trans hp
  unfold discounted
  split <;> positivity

theorem discounted_row {p s : ℝ} (hp : 2 ≤ p) (hs : 0 < s) (a : Bool) :
    (∑ b, discounted p s a b) ≤ exp (4 * (1/p^(1+s))) := by
  have h : 0 < p := by linarith
  have hd : 0 < p-1 := by linarith
  have he : 1 ≤ p^s := one_le_rpow (by linarith) hs.le
  have hi : 0 < p^s := by positivity
  apply le_trans _ (Real.add_one_le_exp _)
  rw [Real.rpow_add h,Real.rpow_one]
  cases a <;> simp only [Fintype.sum_bool,discounted,Squarefree.inv,Bool.false_eq_true,↓reduceIte,
    abs_div,abs_neg,abs_of_pos h,abs_of_pos hd,abs_of_pos (by norm_num : (0:ℝ) < 2),
    one_rpow,abs_one,abs_zero,div_one,zero_div,add_zero]
  · apply add_le_add_right
    rw [mul_one_div,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_div_iff₀ hd h).mpr (by linarith)) hi.le
  · have haux : p / (p-1) = 1 + 1/(p-1) := by field_simp
    rw [haux,add_div,add_comm]
    refine add_le_add ?_ (one_div_le_one_div_of_le zero_lt_one he |>.trans_eq (by simp))
    rw [mul_one_div,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_div_iff₀ hd h).mpr (by linarith)) hi.le

/-- The estimate applies uniformly to all profiles dominated by the
sharp cutoff. -/
theorem discounted_profile (B : Box) (hX : 0 < B.X) {s : ℝ} (hs : 0 < s)
    {w : Divisor B.Place → ℝ} (hw : onBox B w) (m d : Divisor B.Place) :
    |tensor (fun j => Squarefree.inv (B.p j)) m d * w d| ≤
    B.X^s * ∏ j, discounted (B.p j) s (m j) (d j) := by
  have hp : 0 < index B.p d := by
    rw [← HarmonicBox.ix_cast]
    exact_mod_cast HarmonicBox.ix_pos B d
  have hw' : |w d| ≤ B.X^s / (index B.p d)^s := by
    apply (hw d).trans
    unfold cut
    split
    · rename_i hl
      exact (one_le_div (by positivity)).mpr (Real.rpow_le_rpow hp.le hl hs.le)
    · positivity
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left hw' (abs_nonneg _)).trans_eq
  unfold tensor index discounted
  rw [Finset.abs_prod,Finset.prod_div_distrib,
    Real.finset_prod_rpow _ _ (fun j _ => by
      have h := zero_lt_one.trans (B.prime_gt j)
      split <;> positivity)]
  ring

theorem profile_growth (B : Box) (hX : 0 < B.X) {s : ℝ} (hs : 0 < s)
    {w : Divisor B.Place → ℝ} (hw : onBox B w) (m : Divisor B.Place) :
    |Squarefree.coeff B.p w m| ≤ exp (4 * Cost.zetaBound s) * B.X^s := by
  have hsum : (∑ j : B.Place, 1/(B.p j)^(1+s)) ≤ Cost.zetaBound s := by
    have H := Real.summable_one_div_nat_rpow.mpr (show 1 < 1+s by linarith)
    exact (sum_coe_sort B.support (fun j : ℕ => 1/(j:ℝ)^(1+s))).trans_le
      (H.sum_le_tsum B.support (fun _ _ => by positivity))
  unfold Squarefree.coeff applyTo
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun d _ => discounted_profile B hX hs hw m d)).trans
  rw [← mul_sum, ← Fintype.prod_sum (f := fun j b => discounted (B.p j) s (m j) b),
    mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4)))
  rw [mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod
  · exact fun j _ => sum_nonneg fun b _ => discounted_nonneg (B.prime_gt j) _ _ _
  · intro j _
    apply discounted_row _ hs
    unfold Box.p
    exact_mod_cast (HarmonicBox.in_support B _ j.property).two_le

/-- A single constant for all weights, all conductors, all excluded
sets, and all row indices at length K^a. -/
theorem sharp_growth {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ J : Instance, ∀ P : Finset ℕ, ∀ m : Divisor (box J P a).Place,
      |sharp (box J P a).p (box J P a).X m| ≤ M*K J^t := by
  refine ⟨exp (4 * Cost.zetaBound (t/a)), Real.exp_pos _, ?_⟩
  intro J P m
  have hx := zero_lt_one.trans_le (valid J P ha)
  have h := profile_growth _ hx (div_pos ht ha) (onBox_sharp _) m
  have hk := zero_lt_one.trans (weight_gt J)
  have hpow : (box J P a).X^(t/a) = K J^t := by
    change (K J^a)^(t/a) = _
    rw [← Real.rpow_mul hk.le,mul_div_cancel₀ _ ha.ne']
  rw [hpow] at h
  exact h

end QuadraticTwists.Arithmetic.Sieve
