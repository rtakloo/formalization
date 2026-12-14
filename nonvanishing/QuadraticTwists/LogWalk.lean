import QuadraticTwists.LogMass

/-! # The full logarithmic discrepancy for ordered Hecke walks -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve TraceError PrimeMoment WalkTrace Squarefree
open scoped Classical

def loss (A : Box) (Y M : ℝ) (d : ℕ) :=
  d * (log Y * (6*A.normalizer)) + 4*((4*log A.X+2*M) * band A Y d)

variable {A : Box} {Y M : ℝ} {d : ℕ}

theorem loss_pos (hm : PrimeSum.Mertens M) (hy : 1 ≤ Y) (hx : Y^d ≤ A.X) :
    0 ≤ loss A Y M d := by
  have hv := (one_le_pow₀ hy (n := d)).trans hx
  have := hm.1
  have := A.normalizer_pos hv
  have := band_nonneg hy hx
  have := log_nonneg hv
  have := log_nonneg hy
  unfold loss; positivity

def unweighted (A : Box) := ∑ j, log (A.p j) * baseLog A j

theorem log_compare {T : Finset ℕ} {g h : A.Place → ℕ → ℝ} {w : A.Place → ℝ}
    (hw : ∀ i, Budget i (g i) (w i) T) (hh : ∀ i, LogBudget i (h i) (w i) T)
    (hm : PrimeSum.Mertens M) (hy : 1 ≤ Y) (ht : ∀ p ∈ T, (p:ℝ) ≤ Y)
    (hd : T.card ≤ d) (hx : Y^d ≤ A.X) :
    |(∑ j, log (A.p j) * logForm A g h j) -
      (∏ i, residual i (g i) 0) * unweighted A| ≤ (∏ i, w i) * loss A Y M d := by
  let y := A.X/Y^d
  let P := ∏ i, w i
  let b := log Y * (6*A.normalizer)
  have hv := (one_le_pow₀ hy (n := d)).trans hx
  have hn := A.normalizer_pos hv
  have hl : y ≤ A.X := div_le_self (zero_le_one.trans hv) (one_le_pow₀ hy)
  have hP : 0 ≤ P := prod_nonneg fun i _ => budget_pos i (hw i)
  have hb : 0 ≤ b := mul_nonneg (log_nonneg hy) (by positivity)
  have hc : (∑ j : A.Place, if j.val ∈ T then b else 0) ≤ d*b := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have he : (univ.filter (fun i : A.Place => i.val ∈ T)).card ≤ T.card :=
      card_le_card_of_injOn Subtype.val (fun _ hi => (mem_filter.mp hi).2)
        (fun _ _ _ _ e => Subtype.ext e)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (he.trans hd)) hb
  rw [unweighted,Finset.mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add hc
    (mul_le_mul_of_nonneg_left (edge_sum hm hv hl) (by norm_num : (0:ℝ) ≤ 4))) hP)
  rw [Finset.mul_sum  _ _ (4:ℝ),← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hp := log_nonneg (A.prime_gt j).le
  rw [mul_left_comm (∏ i, residual i (g i) 0),← mul_sub,abs_mul,abs_of_nonneg hp]
  by_cases hj : j.val ∈ T
  · rw [if_pos hj]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg hp (edgeCost_pos j hl)))) hP)
    exact (mul_le_mul (log_le_log (zero_lt_one.trans (A.prime_gt j)) (ht _ hj))
      (touched_bound hw hh j hj) (abs_nonneg _) (log_nonneg hy)).trans_eq
      (by unfold P b; ring)
  rw [if_neg hj,zero_add]
  exact (mul_le_mul_of_nonneg_left (untouched_bound hw hh j hj hy ht hd hx) hp).trans_eq
    (by unfold P y; ring)

def LogError (A : Box) (S : Finset ℕ) (Y M : ℝ) (d k : ℕ) (L R : Functional) :=
  ∀ (f v : ℕ → ℝ) (c : ℝ) (g h : A.Place → ℕ → ℝ) (w : A.Place → ℝ) (T : Finset ℕ),
    Decomposes A f c g h → Factors A univ v 1 (fun j => residual j (g j)) →
    (∀ j, Budget j (g j) (w j) T) → (∀ j, LogBudget j (h j) (w j) T) →
    T ⊆ S → T.card + k ≤ d →
      |L f - c * R v * unweighted A| ≤
        cost S d ^ k * (|c| * ((∏ j, w j) * loss A Y M d))

variable {S : Finset ℕ} {k : ℕ} {L R : Functional} {a : ℕ → ℝ}

theorem log_start (hm : PrimeSum.Mertens M) (hy : 1 ≤ Y)
    (hs : ∀ p ∈ S, (p:ℝ) ≤ Y) (hx : Y^d ≤ A.X) :
    LogError A S Y M d 0 (evaluate A) point := by
  intro f v c g h w T hf hv hg hh ht hd
  change |evaluate A f - c * v 1 * _| ≤ _
  rw [log_tensor hf,return_at_one hv,mul_assoc c,← mul_sub,abs_mul,pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_left (log_compare hg hh hm hy (fun p hp => hs p (ht hp)) hd hx)
    (abs_nonneg _)

theorem log_step (hm : PrimeSum.Mertens M) (hy : 1 ≤ Y) (hx : Y^d ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : LogError A S Y M d k L R) :
    LogError A S Y M d (k+1) (push S a L) (push S a R) := by
  intro f v c g u w T hf hv hg hu ht hd
  have hw : 0 ≤ ∏ j, w j := prod_nonneg fun j _ => budget_pos j (hg j)
  have hn := loss_pos hm hy hx
  have hc : 0 ≤ cost S d := by unfold cost; positivity
  rw [push_apply,push_apply,Finset.mul_sum,sum_mul,← sum_sub_distrib,pow_succ',mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_sum S T (d := d) (by omega))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * loss A Y M d))))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  let j : A.Place := ⟨p,hs hp⟩
  have hb := h _ _ _ _ _ _ _ (log_hit j hf) (hit_return hv j) (update_budget j hg) (log_update j hu)
    (insert_subset hp ht) (by have := card_insert_le j.val T; omega)
  have he : (∏ i, Function.update w j (charge j T * w j) i) = charge j T * ∏ i, w i := by
    rw [prod_update_of_mem (mem_univ j),sdiff_singleton_eq_erase,
      mul_assoc,mul_prod_erase _ _ (mem_univ j)]
  rw [he] at hb
  rw [mul_left_comm c (a p),mul_assoc (a p) (c * _),← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (charge_bound (a := a) j T (ha p hp))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * loss A Y M d))))
  change |a p| * _ ≤ |a p| * _ * _
  exact le_of_eq (by ring)

theorem log_iterate (hm : PrimeSum.Mertens M) (hy : 1 ≤ Y) (hx : Y^d ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : LogError A S Y M d k L R) (i : ℕ) :
    LogError A S Y M d (k+i) (iterate S a i L) (iterate S a i R) := by
  induction i with
  | zero => exact h
  | succ i ih => exact log_step hm hy hx hs ha ih

theorem log_estimate (hm : PrimeSum.Mertens M) (hy : 1 ≤ Y) (hs : S ⊆ A.support)
    (ht : ∀ p ∈ S, (p:ℝ) ≤ Y) (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ))
    {b : ℕ → ℝ} (hb : ∀ p ∈ S, |b p| ≤ 1/√(p:ℝ)) (i j : ℕ) (hx : Y^(i+j) ≤ A.X) :
    |evaluate A (insertPair S a b i j (logPiece A.J)) -
      4*cq A.J.D * mixed S a b i j 1 * unweighted A| ≤
    cost S (i+j) ^ (i+j) * (|4*cq A.J.D| * loss A Y M (i+j)) := by
  have h := log_iterate hm hy hx hs hb
    (log_iterate hm hy hx hs ha (log_start hm hy ht hx) i) j
  have hv : Factors A univ (fun n => if n = 1 then 1 else 0) 1
      (fun j => residual j (initial A j)) := by
    simp only [residual_initial]
    exact vacuum_factors A
  have he := h _ _ _ _ _ (fun _ => 1) ∅ (initial_log A) hv
    (fun m => by simp [Budget]) (fun m => by simp [LogBudget]) (empty_subset _) (by simp)
  simp only [iterate_apply,prod_const_one,one_mul,Nat.zero_add] at he
  rw [← insert_vacuum]
  exact he

end QuadraticTwists.Arithmetic.Joint.Offset
