import QuadraticTwists.SharpCost

/-! # The coefficient side of the mollifier norm in §10

The two absolute row sums of the inverse local matrix are
(p+1)/(p−1) and p/(p−1). Both are at most (1−1/p)⁻².
This yields a uniform squared-logarithm bound on each coefficient,
with no additional dependence on the selected row.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree Real Finset

def inverseDensity (p : ℝ) := (1 - 1/p)⁻¹

theorem inverseDensity_eq {p : ℝ} (h : 1 < p) :
    inverseDensity p = p/(p-1) := by
  have hp := zero_lt_one.trans h
  rw [inverseDensity,show 1 - 1/p = (p-1)/p by rw [sub_div,div_self hp.ne'], inv_div]

theorem inverseDensity_pos {p : ℝ} (h : 1 < p) : 0 < inverseDensity p := by
  rw [inverseDensity_eq h]
  exact div_pos (zero_lt_one.trans h) (sub_pos.mpr h)

theorem inverseDensity_prod (B : Box) (hx : 1 ≤ B.X) {M : ℝ} (hm : 0 ≤ M)
    (hp : HarmonicBox.MertensProduct M) :
    (∏ j, inverseDensity (B.p j)) ≤ (1+M) * Harmonic.ℒ B.X := by
  have hL : 0 < Harmonic.ℒ B.X := by
    unfold Harmonic.ℒ
    exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hx)
  rw [← Real.log_le_log_iff (prod_pos (fun j _ => inverseDensity_pos (B.prime_gt j)))
    (by positivity),Real.log_prod _ _ (fun j _ => (inverseDensity_pos (B.prime_gt j)).ne')]
  simp only [inverseDensity,Real.log_inv,Box.p]
  rw [sum_coe_sort B.support (fun q : ℕ => -Real.log (1-1/(q:ℝ)))]
  apply le_trans _ (hp B.X hx)
  apply sum_le_sum_of_subset_of_nonneg (sdiff_subset)
  intro q hq _
  have hq' : 1 < (q:ℝ) := by linarith [(PrimeSum.prime_bounds hq).1]
  have h := zero_lt_one.trans hq'
  exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr ((div_le_one h).mpr hq'.le))
    (sub_le_self _ (by positivity)))

theorem row_log_bound {p : ℝ} (h : 1 < p) (a : Bool) :
    (∑ b, |Squarefree.inv p a b|) ≤ inverseDensity p ^ 2 := by
  have hp := zero_lt_one.trans h
  have hd := sub_pos.mpr h
  rw [inverseDensity_eq h,div_pow]
  cases a <;> simp only [Fintype.sum_bool,Squarefree.inv, abs_div,abs_neg,abs_of_pos hd,
    abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2), abs_one,abs_zero,add_zero]
  · rw [show 2/(p-1)+1 = (2 + (p-1))/(p-1) by rw [add_div,div_self hd.ne'],div_le_div_iff₀ hd (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith [mul_pos hp hd]

theorem profile_log (B : Box) (hx : 1 ≤ B.X) {M : ℝ} (hm : 0 ≤ M)
    (hp : HarmonicBox.MertensProduct M) {w : Divisor B.Place → ℝ} (hw : onBox B w)
    (m : Divisor B.Place) :
    |Squarefree.coeff B.p w m| ≤ ((1+M) * Harmonic.ℒ B.X)^2 := by
  unfold Squarefree.coeff applyTo
  apply (abs_sum_le_sum_abs _ _).trans
  have hr (d : Divisor B.Place) : |w d| ≤ 1 := by
    apply (hw d).trans
    unfold cut
    split <;> norm_num
  simp_rw [abs_mul,tensor,Finset.abs_prod]
  apply (sum_le_sum (fun d _ => mul_le_of_le_one_right
    (prod_nonneg (fun _ _ => abs_nonneg _)) (hr d))).trans
  rw [← Fintype.prod_sum (f := fun j b => |Squarefree.inv (B.p j) (m j) b|)]
  apply le_trans _ (pow_le_pow_left₀
    (prod_nonneg fun j _ => (inverseDensity_pos (B.prime_gt j)).le)
    (inverseDensity_prod B hx hm hp) 2)
  rw [← prod_pow]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun j _ => row_log_bound (B.prime_gt j) (m j))

/-- Here the sum is over the whole Boolean cube. The cutoff is not
needed for this reciprocal sum. -/
theorem reciprocal_log (B : Box) (hx : 1 ≤ B.X) {M : ℝ} (hm : 0 ≤ M)
    (hp : HarmonicBox.MertensProduct M) :
    (∑ m, 1 / index B.p m) ≤ (1+M) * Harmonic.ℒ B.X := by
  apply le_trans _ (inverseDensity_prod B hx hm hp)
  simp only [index,one_div,← prod_inv_distrib]
  rw [← Fintype.prod_sum (f := fun j (a : Bool) => (if a then B.p j else 1)⁻¹)]
  apply prod_le_prod
  · intro j _
    have h := zero_lt_one.trans (B.prime_gt j)
    simp only [Fintype.sum_bool, Bool.false_eq_true,↓reduceIte]
    positivity
  intro j _
  have h := B.prime_gt j
  have h' := zero_lt_one.trans h
  simp only [Fintype.sum_bool, Bool.false_eq_true,↓reduceIte,inv_one,
    inverseDensity_eq h,← one_div]
  rw [div_one,show 1/B.p j + 1 = (1+B.p j)/B.p j by rw [add_div,div_self h'.ne'],
    div_le_div_iff₀ h' (sub_pos.mpr h)]
  nlinarith

theorem sharp_log (B : Box) (hx : 1 ≤ B.X) {M : ℝ} (hm : 0 ≤ M)
    (hp : HarmonicBox.MertensProduct M) (m : Divisor B.Place) :
    |sharp B.p B.X m| ≤ ((1+M) * Harmonic.ℒ B.X)^2 :=
  profile_log B hx hm hp (onBox_sharp B) m

/-- The coefficient sum on the right of the Petersson estimate in §10. -/
theorem sharp_square_log (B : Box) (hx : 1 ≤ B.X) {M : ℝ} (hm : 0 ≤ M)
    (hp : HarmonicBox.MertensProduct M) :
    (∑ m, (sharp B.p B.X m)^2 / index B.p m) ≤ ((1+M) * Harmonic.ℒ B.X)^5 := by
  let A := (1+M) * Harmonic.ℒ B.X
  change _ ≤ A^5
  rw [show A^5 = (A^2)^2 * A by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_log B hx hm hp) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [← sq_abs, mul_one_div]
  apply div_le_div_of_nonneg_right
  · exact pow_le_pow_left₀ (abs_nonneg _) (sharp_log B hx hm hp m) 2
  rw [← HarmonicBox.ix_cast]
  exact Nat.cast_nonneg _

end QuadraticTwists.Arithmetic.Sieve
