import QuadraticTwists.WickCancel

/-! # Removing marked coordinates from both sharp cutoffs -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve Squarefree
open scoped Classical

variable {A : Box} (T : Finset ℕ)

def clearBits (m : Divisor A.Place) : Divisor A.Place :=
  fun j => if j.val ∈ T then false else m j

def reset (j : A.Place) : Block :=
  fun a b => if (if j.val ∈ T then false else a) = b then 1 else 0

theorem clear_apply (f : Divisor A.Place → ℝ) :
    (fun m => f (clearBits T m)) = applyTo (reset T) f := by
  funext m
  unfold applyTo
  rw [sum_eq_single (clearBits T m)]
  · simp [tensor,reset,clearBits]
  · intro n _ hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have he : reset T i (m i) (n i) = 0 := if_neg (Ne.symm hi)
    rw [tensor,prod_eq_zero (mem_univ i) he,zero_mul]
  · simp

def compress (j : A.Place) (M : Block) :=
  join (transpose (reset T j)) (join M (reset T j))

theorem compressed (j : A.Place) (M : Block) :
    compress T j M = if j.val ∈ T then Squarefree.diag (fun b => if b then 0 else total M)
      else M := by
  funext a b
  by_cases h : j.val ∈ T <;> cases a <;> cases b <;>
    simp [compress,join,transpose,Fintype.sum_bool,reset,h,Squarefree.diag,total]

def frozen (A : Box) (y : ℝ) (m : Divisor A.Place) := cut A.p y (clearBits T m)

theorem freeze_form (M : A.Place → Block) (y : ℝ) :
    Squarefree.form M (frozen T A y) (frozen T A y) =
      Squarefree.form (fun j => compress T j (M j)) (cut A.p y) (cut A.p y) := by
  rw [show frozen T A y = applyTo (reset T) (cut A.p y) from clear_apply T (cut A.p y)]
  exact congruence _ _ _ _

theorem indices (m : Divisor A.Place) {Y : ℝ} (hy : 1 ≤ Y)
    (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) :
    index A.p (clearBits T m) ≤ index A.p m ∧
    index A.p m ≤ index A.p (clearBits T m) * Y^T.card := by
  let v (j : A.Place) := if clearBits T m j then A.p j else 1
  let U := univ.filter (fun j : A.Place => j.val ∈ T)
  have hn (j : A.Place) : 0 ≤ v j := by unfold v; split; exact le_trans zero_le_one (A.prime_gt j).le; norm_num
  have hc : U.card ≤ T.card := card_le_card_of_injOn Subtype.val
    (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ h => Subtype.ext h)
  constructor
  · apply prod_le_prod (fun i _ => hn i)
    intro i _
    by_cases h : i.val ∈ T
    · cases he : m i <;> simp [v,clearBits,h,he,(A.prime_gt i).le]
    · simp [v,clearBits,h]
  · calc
      _ ≤ ∏ i, v i * (if i ∈ U then Y else 1) := by
        apply prod_le_prod
        · intro i _; split; exact le_trans zero_le_one (A.prime_gt i).le; norm_num
        intro i _
        by_cases h : i.val ∈ T
        · cases he : m i <;> simp [U,v,clearBits,h,he,hy,show A.p i ≤ Y from ht _ h]
        · simp [U,v,clearBits,h]
      _ = index A.p (clearBits T m) * Y^U.card := by
        have he : (∏ i : A.Place, if i ∈ U then Y else 1) = Y^U.card := by
          rw [← prod_filter,show univ.filter (fun i : A.Place => i ∈ U) = U by ext; simp,prod_const]
        rw [prod_mul_distrib,he]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hc)
        (prod_nonneg (fun i _ => hn i))

def absolute (M : Block) : Block := fun a b => |M a b|

theorem diag_form (A : Box) (u : A.Place → Bool → ℝ) (x : ℝ) :
    Squarefree.form (fun j => Squarefree.diag (u j)) (cut A.p x) (cut A.p x) =
      ∑ m, (∏ j, u j (m j)) * cut A.p x m := by
  refine sum_congr rfl fun m _ => ?_
  have he := diagonal u (cut A.p x) m
  unfold applyTo at he
  calc
    _ = cut A.p x m * ((∏ j, u j (m j)) * cut A.p x m) := by
      rw [← he,Finset.mul_sum]
      exact sum_congr rfl fun n _ => by ring
    _ = _ := by unfold cut; split <;> simp

structure Admissible (A : Box) (M : A.Place → Block) (w : A.Place → ℝ) : Prop where
  pos : ∀ j, 0 ≤ w j
  off : ∀ j, j.val ∉ T → M j = Squarefree.diag (mass (A.p j)) ∧ w j = 1
  onMark : ∀ j, j.val ∈ T → total (absolute (M j)) ≤ w j

variable {T} {M : A.Place → Block} {w : A.Place → ℝ}

theorem mass_pos (j : A.Place) (b : Bool) : 0 ≤ mass (A.p j) b := by
  have := sub_pos.mpr (A.prime_gt j)
  unfold mass; split <;> positivity

theorem compress_abs (h : Admissible T A M w) :
    ∃ u : A.Place → Bool → ℝ,
    (∀ j, compress T j (absolute (M j)) = Squarefree.diag (u j)) ∧
    (∀ j b, 0 ≤ u j b ∧ u j b ≤ w j * mass (A.p j) b) := by
  let u (j : A.Place) (b : Bool) := if j.val ∈ T then
    (if b then 0 else total (absolute (M j))) else mass (A.p j) b
  refine ⟨u,fun j => ?_,fun j b => ?_⟩
  · rw [compressed]
    by_cases hj : j.val ∈ T
    · simp [hj,u]
    rw [if_neg hj,(h.off j hj).1]
    funext a b
    by_cases he : a = b <;> simp [absolute,Squarefree.diag,he,u,hj,abs_of_nonneg (mass_pos j b)]
  · by_cases hj : j.val ∈ T
    · simp only [u,if_pos hj]
      cases b
      · simp only [Bool.false_eq_true,if_false]
        refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _,?_⟩
        simpa [mass] using h.onMark j hj
      · exact ⟨le_rfl,mul_nonneg (h.pos j) (mass_pos j _)⟩
    · simp [u,hj,(h.off j hj).2,mass_pos]

theorem frozen_band (h : Admissible T A M w) {y : ℝ} (hy : y ≤ A.X) :
    Squarefree.form (fun i => absolute (M i)) (frozen T A A.X) (frozen T A A.X) -
    Squarefree.form (fun i => absolute (M i)) (frozen T A y) (frozen T A y) ≤
      (∏ j, w j) * (A.normalizer - H A.p (cut A.p y)) := by
  obtain ⟨u,hu,hb⟩ := compress_abs h
  rw [freeze_form,freeze_form,funext hu,diag_form,diag_form,Box.normalizer,H,H,
    ← sum_sub_distrib,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← mul_sub,← mul_sub,← mul_assoc,weight,← prod_mul_distrib]
  have hc : 0 ≤ cut A.p A.X m - cut A.p y m := by
    apply sub_nonneg.mpr
    by_cases he : index A.p m ≤ y
    · simp [cut,he,he.trans hy]
    · simp only [cut,if_neg he]; split <;> norm_num
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun i _ => (hb i _).1)
    (fun i _ => (hb i _).2)) hc

theorem freeze_error (h : Admissible T A M w) {Y : ℝ} (hy : 1 ≤ Y)
    (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) {d : ℕ} (hd : T.card ≤ d) (hx : Y^d ≤ A.X) :
    |Squarefree.form M (cut A.p A.X) (cut A.p A.X) -
      Squarefree.form M (frozen T A A.X) (frozen T A A.X)| ≤
      (∏ j, w j) * (A.normalizer - H A.p (cut A.p (A.X/Y^d))) := by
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
  apply le_trans _ (frozen_band h (div_le_self (zero_le_one.trans (hv.trans hx)) hv))
  simp only [Squarefree.form,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun m _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  obtain ⟨hm,hm',hm''⟩ := hl m
  obtain ⟨hn,hn',hn''⟩ := hl n
  have ht' : tensor (fun i => absolute (M i)) m n = |tensor M m n| := by
    simp only [tensor,Finset.abs_prod,absolute]
  rw [← sub_mul,abs_mul,ht',← sub_mul,abs_of_nonpos (sub_nonpos.mpr
    (mul_le_mul hm'' hn'' (hn.trans hn') ((hm.trans hm').trans hm''))),neg_sub]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_mul hm' hn' hn (hm.trans hm')) _) (abs_nonneg _)

end QuadraticTwists.Arithmetic.Joint.Offset
