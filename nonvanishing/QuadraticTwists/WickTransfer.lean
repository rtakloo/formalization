import QuadraticTwists.WickModel

/-! # Summing the boundary discrepancy over ordered Hecke walks -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve TraceError PrimeMoment WalkTrace Squarefree
open scoped Classical

def point : Functional where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ErrorBound (A : Box) (S : Finset ℕ) (Y : ℝ) (d k : ℕ) (L R : Functional) :=
  ∀ (f v : ℕ → ℝ) (c : ℝ) (g : A.Place → ℕ → ℝ) (w : A.Place → ℝ) (T : Finset ℕ),
    Factors A univ f c g → Factors A univ v 1 (fun j => residual j (g j)) →
    (∀ j, Budget j (g j) (w j) T) → T ⊆ S → T.card + k ≤ d →
      |L f - c * R v * A.normalizer| ≤
        cost S d ^ k * (|c| * ((∏ j, w j) * (2 * band A Y d)))

variable {A : Box} {S : Finset ℕ} {Y : ℝ} {d k : ℕ} {L R : Functional} {a : ℕ → ℝ}

theorem band_nonneg (hy : 1 ≤ Y) (hx : Y^d ≤ A.X) : 0 ≤ band A Y d := by
  have hv := one_le_pow₀ hy (n := d)
  have he := div_le_self (zero_le_one.trans (hv.trans hx)) hv
  unfold band Box.normalizer H
  apply sub_nonneg.mpr
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun j _ => mass_pos j _)
  unfold cut
  split_ifs <;> first | norm_num; done | exact False.elim (by order)

theorem start_bound (hy : 1 ≤ Y) (hs : ∀ p ∈ S, (p:ℝ) ≤ Y) (hx : Y^d ≤ A.X) :
    ErrorBound A S Y d 0 (evaluate A) point := by
  intro f v c g w T hf hv hg ht hd
  change |Sieve.MixedTransport.paired A A (WalkTrace.contract f 1) - c * v 1 * _| ≤ _
  rw [tensor_identity hf,return_at_one hv,mul_assoc c,← mul_sub,abs_mul,pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_left
    (compare_form hg hy (fun p hp => hs p (ht hp)) hd hx) (abs_nonneg _)

theorem error_step (hy : 1 ≤ Y) (hx : Y^d ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : ErrorBound A S Y d k L R) :
    ErrorBound A S Y d (k+1) (push S a L) (push S a R) := by
  intro f v c g w T hf hv hg ht hd
  have hw : 0 ≤ ∏ j, w j := prod_nonneg fun j _ => budget_pos j (hg j)
  have hn := band_nonneg hy hx
  have hc : 0 ≤ cost S d := by unfold cost; positivity
  rw [push_apply,push_apply,Finset.mul_sum,sum_mul,← sum_sub_distrib,pow_succ',mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_sum S T (d := d) (by omega))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * (2 * band A Y d)))))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  let j : A.Place := ⟨p,hs hp⟩
  have hb := h _ _ _ _ _ _ (hit_factors hf j) (hit_return hv j) (update_budget j hg)
    (insert_subset hp ht) (by have := card_insert_le j.val T; omega)
  have he : (∏ i, Function.update w j (charge j T * w j) i) = charge j T * ∏ i, w i := by
    rw [prod_update_of_mem (mem_univ j),sdiff_singleton_eq_erase,
      mul_assoc,mul_prod_erase _ _ (mem_univ j)]
  rw [he] at hb
  rw [mul_left_comm c (a p),mul_assoc (a p) (c * _),← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (charge_bound (a := a) j T (ha p hp))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * (2 * band A Y d)))))
  change |a p| * _ ≤ |a p| * _ * _
  exact le_of_eq (by ring)

theorem error_iterate (hy : 1 ≤ Y) (hx : Y^d ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : ErrorBound A S Y d k L R) (i : ℕ) :
    ErrorBound A S Y d (k+i) (iterate S a i L) (iterate S a i R) := by
  induction i with
  | zero => exact h
  | succ i ih => exact error_step hy hx hs ha ih

theorem insert_vacuum (S : Finset ℕ) (a b : ℕ → ℝ) (i j : ℕ) :
    insertPair S a b i j (fun n => if n = 1 then 1 else 0) = mixed S a b i j := by
  induction i with
  | zero =>
    rw [mixed,insertPair,WalkTrace.act]
    induction j with
    | zero => rfl
    | succ j ih => rw [WalkTrace.act,ih]; funext n; rw [walk]
  | succ i ih =>
    unfold insertPair at *
    rw [WalkTrace.act,ih,mixed]

theorem return_estimate (hy : 1 ≤ Y) (hs : S ⊆ A.support)
    (ht : ∀ p ∈ S, (p:ℝ) ≤ Y) (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ))
    {b : ℕ → ℝ} (hb : ∀ p ∈ S, |b p| ≤ 1/√(p:ℝ)) (i j : ℕ) (hx : Y^(i+j) ≤ A.X) :
    |evaluate A (insertPair S a b i j (WalkTrace.slope A.J)) -
      4*cq A.J.D * mixed S a b i j 1 * A.normalizer| ≤
    cost S (i+j) ^ (i+j) * (|4*cq A.J.D| * (2 * band A Y (i+j))) := by
  have h := error_iterate hy hx hs hb
    (error_iterate hy hx hs ha (start_bound hy ht hx) i) j
  have hv : Factors A univ (fun n => if n = 1 then 1 else 0) 1
      (fun j => residual j (initial A j)) := by
    simp only [residual_initial]
    exact vacuum_factors A
  have he := h _ _ _ _ (fun _ => 1) ∅ (slope_factors A univ) hv
    (fun m => by simp [Budget]) (empty_subset _) (by simp)
  simp only [iterate_apply,prod_const_one,one_mul,Nat.zero_add] at he
  rw [← insert_vacuum]
  exact he

end QuadraticTwists.Arithmetic.Joint.Offset
