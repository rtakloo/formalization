import QuadraticTwists.SmallProductPlane

/-! # Theorem 20.3. Relative comparison of marked and unmarked forms

The common reference value is the exact unmarked sharp sum. Its
asymptotic is not required for this comparison. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Finset Real Squarefree MixedSeries
open Joint.Offset (total absolute)
open scoped Classical

theorem abs_total (M : Block) : |total M| ≤ total (absolute M) :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

theorem total_nonneg (M : Block) : 0 ≤ total (absolute M) :=
  (abs_nonneg _).trans (abs_total M)

theorem ratio_entry {p e : ℝ} (hp : 2 ≤ p) (he : |e| ≤ 1) :
    total (absolute (MixedSeries.entry p e)) ≤ 6 * |total (MixedSeries.entry p e)| := by
  let b := ((p-2)*e+1)/(p-1)^2
  let a := (1-e)/(p-1)
  have h := sub_pos.mpr (show 1 < p by linarith)
  have he' := abs_le.mp he
  have ha : 0 ≤ a := div_nonneg (by linarith) h.le
  have ha' : a ≤ 2 := (div_le_iff₀ h).mpr (by linarith)
  have hb : |b| ≤ 1 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by linarith : 0 ≤ e+1)]),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr he'.2)])⟩
  have ht : 0 ≤ b+a := by
    unfold b a
    rw [show ((p-2)*e+1)/(p-1)^2+(1-e)/(p-1) = (p-e)/(p-1)^2 by field_simp; ring]
    exact div_nonneg (by linarith) (sq_nonneg _)
  simp only [total,absolute,Fintype.sum_bool,MixedSeries.entry,if_true,if_false,Bool.false_eq_true]
  change |b| + |a| + (|a| + |(1:ℝ)|) ≤ 6 * |b+a+(a+1)|
  rw [abs_one,abs_of_nonneg ha,abs_of_nonneg (by linarith : 0 ≤ b+a+(a+1))]
  linarith

theorem expense_pos (R : Pair) {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    (X Z : ℝ) : 0 ≤ expense R S X Z := by
  have hd := zero_le_one.trans (density_ge R hp)
  unfold expense
  positivity

theorem relative_marks (R : Pair) (L G : Finset ℕ) {S T : Finset ℕ}
    (ht : T ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    (M : ℕ → Block) {X Y r : ℝ} {d : ℕ} (hx : 0 ≤ X) (hy : 1 ≤ Y)
    (hty : ∀ p ∈ T, (p:ℝ) ≤ Y) (hd : T.card ≤ d)
    (hM : ∀ p ∈ S, p ∉ T → M p = plain R L G p)
    (hT : ∀ p ∈ T, plain R L G p = MixedSeries.entry p (MixedDiagonal.ψ R p))
    (hr : (∏ p ∈ T, total (M p)) = r * ∏ p ∈ T, total (plain R L G p)) :
    |sharpBlocks S M X - r * sharpBlocks S (plain R L G) X| ≤
      (∏ p ∈ T, total (absolute (M p))) * ((1 + 6^d) * expense R S X (X/Y^d)) := by
  have h₁ := marked_error R L G ht hp M hx hy hty hd hM
  have h₂ := marked_error R L G ht hp (plain R L G) hx hy hty hd (fun _ _ _ => rfl)
  have h₃ : |r| * (∏ p ∈ T, total (absolute (plain R L G p))) ≤
      6^d * ∏ p ∈ T, total (absolute (M p)) := by
    have h₄ : (∏ p ∈ T, total (absolute (plain R L G p))) ≤
        6^d * |∏ p ∈ T, total (plain R L G p)| := by
      rw [Finset.abs_prod]
      refine le_trans (b:=∏ p ∈ T, 6 * |total (plain R L G p)|)
        (prod_le_prod (fun _ _ => total_nonneg _) (fun p h => ?_)) ?_
      · rw [hT p h]
        exact ratio_entry (by exact_mod_cast (hp p (ht h)).two_le) (MixedCharacter.point_bound R p)
      rw [prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
    apply (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)).trans
    rw [mul_left_comm,← abs_mul,← hr,Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => abs_nonneg _)
      (fun _ _ => abs_total _)) (by positivity)
  rw [hr,mul_assoc r] at h₁
  have hb := mul_le_mul_of_nonneg_right h₃ (expense_pos R hp X (X/Y^d))
  have hc := mul_le_mul_of_nonneg_left h₂ (abs_nonneg r)
  rw [← mul_assoc] at hc
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ (le_trans ?_ (hc.trans hb))).trans_eq ?_)
  · rw [abs_sub_comm,← mul_sub,abs_mul]
  ring

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
