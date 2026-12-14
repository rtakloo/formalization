import QuadraticTwists.CrossEstimate

/-! # The mixed main term after summation over all short walks -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Cross
open Finset Real Sieve TraceError PrimeMoment WalkTrace Squarefree
open Offset (Factors Functional cost point push push_apply charge cost_sum hit_factors
  charge_bound iterate iterate_apply insert_vacuum vacuum_factors)
open MixedSeries (Uniform allowance baseTerm)
open scoped Classical

def evaluate (Q : Pair) (A : Box) : Functional where
  toFun f := common Q A f
  map_add' f g := by
    simp only [common,entry,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r f := by
    simp only [common,entry,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def ErrorBound (Q : Pair) (A : Box) (P S : Finset ℕ) (C Y : ℝ) (d k : ℕ)
    (L R : Functional) :=
  ∀ (f v : ℕ → ℝ) (c : ℝ) (g : A.Place → ℕ → ℝ) (w : A.Place → ℝ) (T : Finset ℕ),
    Factors A univ f c g → Factors A univ v 1 (fun j => residual Q j (g j)) →
    (∀ j, Budget Q j (g j) (w j) T) → T ⊆ S → T.card + k ≤ d →
      |L f - c * R v * baseTerm Q P A.X| ≤
        cost S d ^ k * (|c| * ((∏ j, w j) * allowance C A.X Y d))

variable {Q : Pair} {A : Box} {P S : Finset ℕ} {C Y : ℝ} {d k : ℕ}
    {L R : Functional} {a : ℕ → ℝ}

theorem initial_estimate (hr : Good Q A) (he : A.support = primes A.X \ P)
    (hc : 0 ≤ C) (hu : Uniform Q P C) (hx : 1 ≤ A.X) (hy : 1 ≤ Y)
    (hs : S ⊆ A.support) (ht : ∀ p ∈ S, (p:ℝ) ≤ Y) :
    ErrorBound Q A P S C Y d 0 (evaluate Q A) point := by
  intro f v c g w T hf hv hg hT hd
  have hv' : v 1 = ∏ j, residual Q j (g j) 0 := by
    simpa [Offset.num] using hv (fun _ => 0)
  change |common Q A f - c * v 1 * _| ≤ _
  rw [tensor_identity Q hf,hv',mul_assoc c,← mul_sub,abs_mul,pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_left
    (Cross.compare hr he hc hu hx hy (hT.trans hs) (fun p hp => ht _ (hT hp)) hd hg) (abs_nonneg _)

theorem error_step (hC : 0 ≤ C) (hy : 1 ≤ Y) (hx : 1 ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : ErrorBound Q A P S C Y d k L R) :
    ErrorBound Q A P S C Y d (k+1) (push S a L) (push S a R) := by
  intro f v c g w T hf hv hg ht hd
  have hw : 0 ≤ ∏ j, w j := prod_nonneg fun j _ => budget_pos Q j (hg j)
  have hn := allowance_pos hC hx hy d
  have hc : 0 ≤ cost S d := by unfold cost; positivity
  rw [push_apply,push_apply,Finset.mul_sum,sum_mul,← sum_sub_distrib,pow_succ',mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_sum S T (d := d) (by omega))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * allowance C A.X Y d))))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  let j : A.Place := ⟨p,hs hp⟩
  have hb := h _ _ _ _ _ _ (hit_factors hf j) (hit_return Q j hv) (update_budget Q j hg)
    (insert_subset hp ht) (by have := card_insert_le j.val T; omega)
  have he : (∏ i, Function.update w j (charge j T * w j) i) = charge j T * ∏ i, w i := by
    rw [prod_update_of_mem (mem_univ j),sdiff_singleton_eq_erase,
      mul_assoc,mul_prod_erase _ _ (mem_univ j)]
  rw [he] at hb
  rw [mul_left_comm c (a p),mul_assoc (a p) (c * _),← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (charge_bound (a := a) j T (ha p hp))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * allowance C A.X Y d))))
  change |a p| * _ ≤ |a p| * _ * _
  exact le_of_eq (by ring)

theorem error_iterate (hC : 0 ≤ C) (hy : 1 ≤ Y) (hx : 1 ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : ErrorBound Q A P S C Y d k L R) (i : ℕ) :
    ErrorBound Q A P S C Y d (k+i) (iterate S a i L) (iterate S a i R) := by
  induction i with
  | zero => exact h
  | succ i ih => exact error_step hC hy hx hs ha ih

theorem walk_estimate (hr : Good Q A) (he : A.support = primes A.X \ P)
    (hc : 0 ≤ C) (hu : Uniform Q P C) (hx : 1 ≤ A.X) (hy : 1 ≤ Y)
    (hs : S ⊆ A.support) (ht : ∀ p ∈ S, (p:ℝ) ≤ Y)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ))
    {b : ℕ → ℝ} (hb : ∀ p ∈ S, |b p| ≤ 1/√(p:ℝ)) (i j : ℕ) :
    |common Q A (insertPair S a b i j (mixedMain Q)) -
      4*Lproduct Q * mixed S a b i j 1 * baseTerm Q P A.X| ≤
      cost S (i+j) ^ (i+j) * (|4*Lproduct Q| * allowance C A.X Y (i+j)) := by
  have h := error_iterate hc hy hx hs hb (error_iterate hc hy hx hs ha
    (initial_estimate (d := i+j) hr he hc hu hx hy hs ht) i) j
  have hv : Factors A univ (fun n => if n = 1 then 1 else 0) 1
      (fun j => residual Q j (start Q A j)) := by
    simp only [residual_initial]
    exact vacuum_factors A
  have he' := h _ _ _ _ (fun _ => 1) ∅ (factors Q A univ) hv
    (fun m => by simp [Budget]) (empty_subset _) (by simp)
  simp only [iterate_apply,prod_const_one,one_mul,Nat.zero_add] at he'
  rw [← insert_vacuum]
  exact he'

end QuadraticTwists.Arithmetic.Joint.Cross
