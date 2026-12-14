import QuadraticTwists.LogBand

/-! # Total logarithmic cost of a divisor band -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve Squarefree
open scoped Classical

variable {A : Box} {M : ℝ} {y : ℝ}

theorem excess_sum (hm : PrimeSum.Mertens M) (hx : 1 ≤ A.X)
    (m : Divisor A.Place) (hu : index A.p m ≤ A.X) :
    ∑ j, log (A.p j) * excess j (m j) ≤ 4*log A.X + 2*M := by
  have h1 : ∑ j : A.Place, PrimeSum.a j.val ≤ log A.X + M := by
    rw [Finset.sum_coe_sort A.support PrimeSum.a]
    have hs : A.support ⊆ primes A.X := sdiff_subset
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ h _ => (PrimeSum.a_bounds h).1)).trans
    change PrimeSum.A A.X ≤ _
    linarith [(abs_le.mp (hm.2 A.X hx)).2]
  have hn (i : A.Place) (_ : i ∈ (univ : Finset A.Place)) :
      0 < (if m i then A.p i else 1) := by split; exact zero_lt_one.trans (A.prime_gt i); norm_num
  have h2 := log_le_log (prod_pos hn) hu
  rw [log_prod _ _ (fun i hi => (hn i hi).ne')] at h2
  have he (j : A.Place) : log (A.p j) * excess j (m j) =
      2 * PrimeSum.a j.val + 2 * log (if m j then A.p j else 1) := by
    cases h : m j <;> simp [excess,PrimeSum.a,Box.p] <;> ring
  simp_rw [he,sum_add_distrib,← Finset.mul_sum]
  linarith

theorem edge_sum (hm : PrimeSum.Mertens M) (hx : 1 ≤ A.X) (hy : y ≤ A.X) :
    (∑ j : A.Place, log (A.p j) * edgeCost j y) ≤
      (4*log A.X+2*M) * (A.normalizer - H A.p (cut A.p y)) := by
  simp only [edgeCost,Finset.mul_sum]
  rw [sum_comm,Box.normalizer,H,H,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  by_cases hu : index A.p m ≤ A.X
  · have hn : 0 ≤ weight A.p m := prod_nonneg fun i _ => mass_pos i _
    rw [← mul_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_right (excess_sum hm hx m hu)
      (mul_nonneg hn (edge_pos hy m)))
    rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  · have hl : ¬index A.p m ≤ y := fun h => hu (h.trans hy)
    simp [edge,cut,hl,hu]

variable {g h : A.Place → ℕ → ℝ} {w : A.Place → ℝ} {T : Finset ℕ}

def baseLog (A : Box) (j : A.Place) :=
  logForm A (initial A) (derivativeRow (A := A)) j

theorem base_matrix (j : A.Place) :
    changed A (replaceRow j (initial A) (derivativeRow (A := A))) =
      patch (fun i => Squarefree.diag (mass (A.p i))) j := by
  funext i
  by_cases he : i = j
  · subst i
    rw [patch,Function.update_self,← derivative_block,changed,changed,blocks,blocks,
      replaceRow,Function.update_self]
  rw [patch,Function.update_of_ne he,← original i,changed,changed,blocks,blocks,
    replaceRow,Function.update_of_ne he]

theorem base_bound (j : A.Place) :
    |baseLog A j| ≤ 2 * A.normalizer := by
  let u (i : A.Place) : ℝ := if i = j then 2 else 1
  have hp : 2 ≤ A.p j := by unfold Box.p; exact_mod_cast (HarmonicBox.in_support A _ j.property).two_le
  have hh : 0 < A.p j-1 := by linarith
  have hr := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (show 1 ≤ A.p j-1 by linarith)
  unfold baseLog logForm
  rw [base_matrix,← show (∏ i, u i) = 2 by simp [u]]
  apply form_bound
  · intro i; unfold u; split <;> norm_num
  · intro i
    by_cases hi : i = j
    · subst i
      simpa [patch,u,rowSum,Fintype.sum_bool,logBlock,abs_div,abs_of_pos hh] using hr.trans
        (show (1:ℝ)/1 ≤ 2 by norm_num)
    simp [patch,hi,u,rowSum,Fintype.sum_bool,Squarefree.diag,mass]
  · intro i
    by_cases hi : i = j
    · subst i
      simp only [patch,Function.update_self,u,if_true,rowSum,Fintype.sum_bool,
        logBlock,abs_div,abs_neg,abs_one,abs_zero,abs_of_pos hh,abs_of_pos (pow_pos hh 2)]
      have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
        (one_le_pow₀ (show 1 ≤ A.p j-1 by linarith) (n := 2))
      linarith
    simp [patch,hi,u,rowSum,Fintype.sum_bool,Squarefree.diag,mass,
      abs_of_pos (inv_pos.mpr (sub_pos.mpr (A.prime_gt i)))]

theorem residual_le (hw : ∀ i, Budget i (g i) (w i) T) (j : A.Place) :
    |residual j (g j) 0| ≤ w j := by
  by_cases hj : j.val ∈ T
  · have ht : |total (changed A g j)| ≤ w j :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans
        ((admissible_changed hw).onMark j hj))
    rw [total_changed,abs_mul] at ht
    exact (le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left
      (one_div_nonneg.mpr (sub_nonneg.mpr (A.prime_gt j).le))).trans (le_abs_self _))).trans ht
  have hu := hw j
  rw [Budget,if_neg hj] at hu
  simp [hu.1,hu.2,residual_initial,vacuum]

theorem touched_bound (hw : ∀ i, Budget i (g i) (w i) T)
    (hh : ∀ i, LogBudget i (h i) (w i) T) (j : A.Place) (hj : j.val ∈ T)
    :
    |logForm A g h j - (∏ i, residual i (g i) 0) * baseLog A j| ≤
      (∏ i, w i) * (6*A.normalizer) := by
  have hb : ∀ i, Budget i (replaceRow j g h i) (Function.update w j (4*w j) i) T := by
    intro i
    by_cases hi : i = j
    · subst i
      have ht := hh j
      rw [LogBudget,if_pos hj] at ht
      rw [Budget,if_pos hj,replaceRow,Function.update_self,Function.update_self,
        show 4*w j/256 = 4*(w j/256) by ring]
      exact ht
    simpa [replaceRow,hi] using hw i
  have hr := form_bound A _ _ (fun i => budget_pos i (hb i))
    (fun i => (budget_rows i (hb i)).1) (fun i => (budget_rows i (hb i)).2)
  rw [prod_update_of_mem (mem_univ j),sdiff_singleton_eq_erase,
    mul_assoc 4,mul_prod_erase _ _ (mem_univ j)] at hr
  have hv : |∏ i, residual i (g i) 0| ≤ ∏ i, w i := by
    rw [Finset.abs_prod]
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => residual_le hw i)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add hr (mul_le_mul hv (base_bound j) (abs_nonneg _)
    ((abs_nonneg _).trans hv))).trans_eq (by ring)

theorem untouched_bound (hw : ∀ i, Budget i (g i) (w i) T)
    (hh : ∀ i, LogBudget i (h i) (w i) T) (j : A.Place) (hj : j.val ∉ T)
    {Y : ℝ} (hy : 1 ≤ Y) (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) {d : ℕ} (hd : T.card ≤ d)
    (hx : Y^d ≤ A.X) :
    |logForm A g h j - (∏ i, residual i (g i) 0) * baseLog A j| ≤
      (∏ i, w i) * (4 * edgeCost j (A.X/Y^d)) := by
  have hu := admissible_changed hw
  have hv := admissible_model hw
  have hg := hw j
  have hl := hh j
  rw [Budget,if_neg hj] at hg
  rw [LogBudget,if_neg hj] at hl
  have ha : changed A (replaceRow j g h) = patch (changed A g) j := by
    funext i
    by_cases he : i = j
    · subst i
      rw [patch,Function.update_self,← derivative_block,changed,changed,blocks,blocks,
        replaceRow,Function.update_self,hl.1]
    rw [patch,Function.update_of_ne he,changed,changed,blocks,blocks,replaceRow,
      Function.update_of_ne he]
  have hb : Squarefree.form (patch (model A g) j) (cut A.p A.X) (cut A.p A.X) =
      (∏ i, residual i (g i) 0) * baseLog A j := by
    simp only [baseLog,logForm,base_matrix,Squarefree.form,Finset.mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [mul_left_comm (∏ i, residual i (g i) 0),tensor,tensor,← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases he : i = j
    · subst i; simp [patch,hg.1,residual_initial,vacuum]
    simp [patch,he,model,Squarefree.diag,mul_ite]
  have eq : (fun i => compress T i (patch (changed A g) j i)) =
      fun i => compress T i (patch (model A g) j i) := by
    funext i
    by_cases he : i = j
    · subst i; simp [patch]
    simp only [patch,Function.update_of_ne he,compressed,model_total]
    by_cases hi : i.val ∈ T
    · simp [hi]
    rw [if_neg hi,if_neg hi,(hu.off i hi).1,(hv.off i hi).1]
  have h1 := patch_error hu j hj hy ht hd hx
  have h2 := patch_error hv j hj hy ht hd hx
  rw [freeze_form,eq] at h1
  rw [freeze_form,hb] at h2
  unfold logForm
  rw [ha]
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 ((abs_sub_comm _ _).le.trans h2)).trans_eq
    (by ring))

end QuadraticTwists.Arithmetic.Joint.Offset
