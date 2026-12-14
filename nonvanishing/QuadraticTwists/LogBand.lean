import QuadraticTwists.LogRows

/-! # Boundary error when the logarithm is at an unvisited prime -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve Squarefree
open scoped Classical
variable {A : Box} {T : Finset ℕ} {M : A.Place → Block} {w : A.Place → ℝ}

def excess (j : A.Place) (b : Bool) := 2/A.p j + if b then 2 else 0

def edge (A : Box) (y : ℝ) (m : Divisor A.Place) := cut A.p A.X m - cut A.p y m

theorem edge_pos {y : ℝ} (hy : y ≤ A.X) (m : Divisor A.Place) : 0 ≤ edge A y m := by
  unfold edge cut
  split_ifs <;> first | norm_num; done | exfalso; order

theorem extra_pos (j : A.Place) (b : Bool) : 0 ≤ excess j b := by
  have hp := zero_lt_one.trans (A.prime_gt j)
  unfold excess; split <;> positivity

def patch (M : A.Place → Block) (j : A.Place) :=
  Function.update M j (logBlock (A.p j))

def folded (T : Finset ℕ) (M : A.Place → Block) (i : A.Place) :=
  compress T i (absolute (M i))

theorem fold_symm (h : Admissible T A M w) (j : A.Place) (hj : j.val ∉ T)
    (m n : Divisor A.Place) :
    tensor (folded T (patch M j)) m n = tensor (folded T (patch M j)) n m := by
  obtain ⟨u,hu,_⟩ := compress_abs h
  apply prod_congr rfl
  intro i _
  by_cases he : i = j
  · subst i
    cases hm : m j <;> cases hn : n j <;>
      simp [folded,patch,compressed,hj,absolute,logBlock,hm,hn]
  simp only [folded,patch,Function.update_of_ne he,hu]
  cases hm : m i <;> cases hn : n i <;> simp [Squarefree.diag]

theorem fold_pos (T : Finset ℕ) (M : A.Place → Block) (i : A.Place) (a b : Bool) :
    0 ≤ folded T M i a b := by
  rw [folded,compressed]
  have hn : 0 ≤ total (absolute (M i)) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  split
  · cases a <;> cases b <;> simp [Squarefree.diag,hn]
  · exact abs_nonneg _

theorem extra_row (j : A.Place) (b : Bool) :
    (∑ a, |logBlock (A.p j) b a|) ≤ mass (A.p j) b * excess j b := by
  have hp : 2 ≤ A.p j := by unfold Box.p; exact_mod_cast (HarmonicBox.in_support A _ j.property).two_le
  have h0 : 0 < A.p j := by linarith
  have h1 : 0 < A.p j - 1 := by linarith
  cases b <;> simp only [Fintype.sum_bool,logBlock,abs_div,abs_neg,abs_one,abs_zero,
    abs_of_pos h1,abs_of_pos (pow_pos h1 2),mass,excess,Bool.false_eq_true,if_false,if_true,
    one_mul,add_zero]
  · rw [div_le_div_iff₀ h1 h0]; linarith
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (show 1 ≤ A.p j - 1 by linarith)
  rw [show 1/(A.p j-1)^2 = (1/(A.p j-1))*(1/(A.p j-1)) by rw [← sq,div_pow,one_pow]]
  nlinarith [show 0 ≤ 1/(A.p j-1) by positivity,show 0 ≤ 2/A.p j by positivity]

theorem fold_row (h : Admissible T A M w) (j : A.Place) (hj : j.val ∉ T)
    (m : Divisor A.Place) :
    (∑ n, tensor (folded T (patch M j)) m n) ≤ (∏ i, w i) * (weight A.p m * excess j (m j)) := by
  obtain ⟨u,hu,hb⟩ := compress_abs h
  have he : (∏ i, w i) * (weight A.p m * excess j (m j)) =
      ∏ i, (w i * mass (A.p i) (m i)) * (if i = j then excess j (m j) else 1) := by
    rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq',if_pos (mem_univ j),weight,mul_assoc]
  unfold tensor
  rw [he,← Fintype.prod_sum (f := fun i b => folded T (patch M j) i (m i) b)]
  apply prod_le_prod (fun i _ => sum_nonneg fun b _ => fold_pos _ _ _ _ _)
  intro i _
  by_cases hi : i = j
  · subst i
    simp only [folded,patch,Function.update_self,compressed,if_neg hj,(h.off j hj).2,one_mul,if_true]
    exact extra_row j _
  simp only [if_neg hi,mul_one,folded,patch,Function.update_of_ne hi,hu,Squarefree.diag,
    sum_ite_eq,mem_univ,if_true]
  exact (hb i _).2

def edgeCost (j : A.Place) (y : ℝ) :=
  ∑ m, edge A y m * (weight A.p m * excess j (m j))

theorem edgeCost_pos (j : A.Place) {y : ℝ} (hy : y ≤ A.X) : 0 ≤ edgeCost j y :=
  sum_nonneg fun m _ => mul_nonneg (edge_pos hy m)
    (mul_nonneg (prod_nonneg fun i _ => mass_pos i _) (extra_pos j _))

theorem fold_band (h : Admissible T A M w) (j : A.Place) (hj : j.val ∉ T)
    {y : ℝ} (hy : y ≤ A.X) :
    Squarefree.form (fun i => absolute (patch M j i)) (frozen T A A.X) (frozen T A A.X) -
    Squarefree.form (fun i => absolute (patch M j i)) (frozen T A y) (frozen T A y) ≤
    (∏ i, w i) * (2 * edgeCost j y) := by
  let F := folded T (patch M j)
  let G (m n : Divisor A.Place) := edge A y m * tensor F m n
  have he : (∑ m, ∑ n, G m n) ≤ (∏ i, w i) * edgeCost j y := by
    rw [edgeCost,Finset.mul_sum]
    refine sum_le_sum fun m _ => ?_
    simp only [G,← Finset.mul_sum]
    rw [mul_left_comm (∏ i, w i)]
    exact mul_le_mul_of_nonneg_left (fold_row h j hj m) (edge_pos hy m)
  have he' : (∑ m, ∑ n, (G m n + G n m)) ≤ (∏ i, w i) * (2 * edgeCost j y) := by
    simp only [sum_add_distrib,two_mul,mul_add]
    exact add_le_add he (sum_comm.le.trans he)
  rw [freeze_form,freeze_form]
  apply le_trans _ he'
  simp only [Squarefree.form,← sum_sub_distrib]
  refine sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
  unfold G F
  rw [fold_symm h j hj n m,← add_mul,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => fold_pos _ _ _ _ _)
  have hm := edge_pos hy m
  have hn := edge_pos hy n
  unfold edge cut at *
  split_ifs at * <;> norm_num at *

theorem patch_error (h : Admissible T A M w) (j : A.Place) (hj : j.val ∉ T) {Y : ℝ} (hy : 1 ≤ Y)
    (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) {d : ℕ} (hd : T.card ≤ d) (hx : Y^d ≤ A.X) :
    |Squarefree.form (patch M j) (cut A.p A.X) (cut A.p A.X) -
      Squarefree.form (patch M j) (frozen T A A.X) (frozen T A A.X)| ≤
      (∏ j, w j) * (2 * edgeCost j (A.X/Y^d)) := by
  have hp : 0 < Y := zero_lt_one.trans_le hy
  have hv : 1 ≤ Y^d := one_le_pow₀ hy
  have hl (m : Divisor A.Place) :
      0 ≤ frozen T A (A.X/Y^d) m ∧ frozen T A (A.X/Y^d) m ≤ cut A.p A.X m ∧
      cut A.p A.X m ≤ frozen T A A.X m := by
    obtain ⟨h1,h2⟩ := indices T m hy ht
    have hn : 0 ≤ index A.p (clearBits T m) := by
      apply prod_nonneg
      intro i _
      split; exact le_trans zero_le_one (A.prime_gt i).le; norm_num
    have he : index A.p (clearBits T m) ≤ A.X/Y^d → index A.p m ≤ A.X :=
      fun hh => h2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hd) hn).trans
        ((le_div_iff₀ (by positivity : 0 < Y^d)).mp hh))
    unfold frozen cut
    split_ifs <;> first | norm_num; done | exfalso; solve_by_elim [le_trans]
  apply le_trans _ (fold_band h j hj (div_le_self (zero_le_one.trans (hv.trans hx)) hv))
  simp only [Squarefree.form,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun m _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  obtain ⟨hm,hm',hm''⟩ := hl m
  obtain ⟨hn,hn',hn''⟩ := hl n
  have ht' : tensor (fun i => absolute (patch M j i)) m n = |tensor (patch M j) m n| := by
    simp only [tensor,Finset.abs_prod,absolute]
  rw [← sub_mul,abs_mul,ht',← sub_mul,abs_of_nonpos (sub_nonpos.mpr
    (mul_le_mul hm'' hn'' (hn.trans hn') ((hm.trans hm').trans hm''))),neg_sub]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_mul hm' hn' hn (hm.trans hm')) _) (abs_nonneg _)

end QuadraticTwists.Arithmetic.Joint.Offset
