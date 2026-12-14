import QuadraticTwists.ProfileSquare

/-! # Boundary energies of a truncated squarefree profile in §10

A toggle at a single place contributes two cross terms. Group both
with the diagonal term at the divisor containing that prime, so all
three terms carry the mass of the larger divisor.
-/
noncomputable section
namespace QuadraticTwists.Squarefree
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem marked_form (p : ι → ℝ) (j : ι) (w : Divisor ι → ℝ) :
    form (atPlace p j) w w =
    ∑ m, if m j then
      -(weight p m * w m) * (w m / (p j-1) + 2 * w (flipAt j m))
    else 0 := by
  let F := fun m n => w m * w n * tensor (atPlace p j) m n
  have sym (m : Divisor ι) : F (flipAt j m) m = F m (flipAt j m) := by
    have hs : tensor (atPlace p j) (flipAt j m) m = tensor (atPlace p j) m (flipAt j m) := by
      apply prod_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        cases hm : m j <;> simp [atPlace,flipAt,hm,logBlock]
      · simp [flipAt,h]
    unfold F
    rw [hs,mul_comm (w (flipAt j m))]
  let g := fun m : Divisor ι => if m j then F m (flipAt j m) else 0
  have hcross (m : Divisor ι) : F m (flipAt j m) = g m + g (flipAt j m) := by
    simp only [g,flip_twice,sym]
    cases hm : m j <;> simp [flipAt,hm]
  change (∑ m, ∑ n, F m n) = _
  rw [pair_sum j F (fun m n h h' => by simp [F,other_zero p j m n h h'])]
  simp_rw [hcross,sum_add_distrib,flip_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  dsimp only [g,F]
  rw [sparse p j m m (by simp),sparse p j m (flipAt j m) (fun i hi => by simp [flipAt,hi])]
  have hw : weight p m = rest p j m * mass (p j) (m j) :=
    (prod_erase_mul _ _ (mem_univ j)).symm
  rw [hw]
  cases hm : m j
  · simp [logBlock]
  · have hf : flipAt j m j = false := by simp [flipAt,hm]
    simp only [if_true,logBlock,hf,mass,div_eq_mul_inv,← inv_pow]
    ring

omit [DecidableEq ι] in
theorem boundary_weight_pos (p : ι → ℝ) (hp : ∀ i, 2 ≤ p i) (m : Divisor ι) :
    0 < weight p m := by
  refine prod_pos fun i _ => ?_
  unfold mass
  split
  · exact one_div_pos.mpr (by linarith [hp i])
  · exact one_pos

omit [DecidableEq ι] in
theorem boundary_unit (p : ι → ℝ) {X Y : ℝ} {w : Divisor ι → ℝ}
    (hw : ∀ d, |w d| ≤ cut p X d - cut p Y d) (m : Divisor ι) :
    |w m| ≤ 1 := by
  apply (hw m).trans
  unfold cut
  split <;> split <;> norm_num

theorem marked_form_le (p : ι → ℝ) (hp : ∀ i, 2 ≤ p i) {X Y : ℝ}
    {w : Divisor ι → ℝ} (hw : ∀ d, |w d| ≤ cut p X d - cut p Y d) (j : ι) :
    |form (atPlace p j) w w| ≤
      ∑ m, if m j then 3 * weight p m * |w m| else 0 := by
  rw [marked_form]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  split
  · have h₁ : |w m / (p j - 1)| ≤ 1 := by
      rw [abs_div,abs_of_pos (by linarith [hp j] : 0 < p j - 1)]
      exact (div_le_self (abs_nonneg _) (by linarith [hp j])).trans (boundary_unit p hw _)
    have h₂ : |2 * w (flipAt j m)| ≤ 2 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_of_le_one_right (by norm_num) (boundary_unit p hw _)
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos (boundary_weight_pos p hp m)]
    apply (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      (mul_nonneg (boundary_weight_pos p hp m).le (abs_nonneg _))).trans_eq
    ring
  · simp

omit [DecidableEq ι] in
theorem boundary_index_pos (p : ι → ℝ) (hp : ∀ i, 2 ≤ p i) (m : Divisor ι) :
    0 < index p m := by
  refine prod_pos fun i _ => ?_
  split
  · linarith [hp i]
  · exact one_pos

omit [DecidableEq ι] in
theorem log_index_eq (p : ι → ℝ) (hp : ∀ i, 2 ≤ p i) (m : Divisor ι) :
    log (index p m) = ∑ j, if m j then log (p j) else 0 := by
  rw [index,Real.log_prod]
  · refine sum_congr rfl fun j _ => ?_
    split <;> simp
  · intro i _
    split
    · linarith [hp i]
    · exact one_ne_zero

theorem energy_le (p : ι → ℝ) (hp : ∀ i, 2 ≤ p i) {X Y : ℝ}
    (_hy : 1 ≤ Y) (_hx : Y ≤ X) {w : Divisor ι → ℝ}
    (hw : ∀ d, |w d| ≤ cut p X d - cut p Y d) :
    |energy p w| ≤ H p (cut p X) - H p (cut p Y) := by
  rw [energy,H,H,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  have hm := boundary_weight_pos p hp m
  rw [abs_mul,abs_mul,abs_of_pos hm,← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
    (boundary_unit p hw m)).trans (hw m)) hm.le

theorem logEnergy_le (p : ι → ℝ) (hp : ∀ i, 2 ≤ p i) {X Y : ℝ}
    (hy : 1 ≤ Y) (hx : Y ≤ X) {w : Divisor ι → ℝ}
    (hw : ∀ d, |w d| ≤ cut p X d - cut p Y d) :
    |logEnergy p w| ≤ 3 * log X * (H p (cut p X) - H p (cut p Y)) := by
  have hlog (j : ι) : 0 ≤ log (p j) := Real.log_nonneg (by linarith [hp j])
  have hX := Real.log_nonneg (hy.trans hx)
  calc
    _ ≤ ∑ j, ∑ m : Divisor ι,
        (if m j then log (p j) else 0) * (3 * weight p m * |w m|) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (hlog j)]
      apply (mul_le_mul_of_nonneg_left (marked_form_le p hp hw j) (hlog j)).trans_eq
      rw [Finset.mul_sum]
      exact sum_congr rfl fun m _ => by split <;> simp
    _ = ∑ m : Divisor ι, log (index p m) * (3 * weight p m * |w m|) := by
      rw [sum_comm]
      exact sum_congr rfl fun m _ => by rw [log_index_eq p hp,Finset.sum_mul]
    _ ≤ _ := by
      rw [H,H,← Finset.sum_sub_distrib,Finset.mul_sum]
      refine sum_le_sum fun m _ => ?_
      have hm := boundary_weight_pos p hp m
      rw [← mul_sub]
      by_cases ht : index p m ≤ X
      · apply (mul_le_mul_of_nonneg_right
          (Real.log_le_log (boundary_index_pos p hp m) ht) (by positivity :
            0 ≤ 3 * weight p m * |w m|)).trans
        rw [show log X * (3 * weight p m * |w m|) = 3 * log X * (weight p m * |w m|) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw m) hm.le) (by positivity)
      · have hv := hw m
        have ht' : ¬index p m ≤ Y := fun h => ht (h.trans hx)
        simp only [cut,if_neg ht,if_neg ht',sub_zero] at hv ⊢
        rw [le_antisymm hv (abs_nonneg _)]
        simp

end QuadraticTwists.Squarefree
