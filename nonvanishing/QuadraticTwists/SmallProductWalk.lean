import QuadraticTwists.SmallProductCompare
import QuadraticTwists.CrossWalk

/-! # Theorem 20.3. Summing the mixed comparison over short Hecke walks -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Finset Real Joint Joint.Cross TraceError Joint.PrimeMoment Joint.WalkTrace Squarefree
open Joint.Offset (Factors Functional cost point push push_apply charge cost_sum hit_factors
  charge_bound iterate iterate_apply insert_vacuum vacuum_factors)
open scoped Classical

def evaluate (B D : Box) : Functional where
  toFun f := MixedTransport.paired B D (WalkTrace.contract f 1)
  map_add' f g := by
    simp only [MixedTransport.paired,WalkTrace.contract,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r f := by
    simp only [MixedTransport.paired,WalkTrace.contract,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def ErrorBound (Q : Pair) (A B D : Box) (S : Finset ℕ) (Y : ℝ) (d k : ℕ)
    (L R : Functional) :=
  ∀ (f v : ℕ → ℝ) (c : ℝ) (g : A.Place → ℕ → ℝ) (w : A.Place → ℝ) (T : Finset ℕ),
    Factors A univ f c g → Factors A univ v 1 (fun j => Cross.residual Q j (g j)) →
    (∀ j, Budget Q j (g j) (w j) T) → T ⊆ S → T.card + k ≤ d →
      |L f - c * R v * baseline Q A B D| ≤
        cost S d ^ k * (|c| * ((∏ j, w j) * budget Q A Y d))

variable {Q : Pair} {A B D : Box} {S : Finset ℕ} {Y : ℝ} {d k : ℕ}
    {L R : Functional} {a : ℕ → ℝ}

theorem initial_estimate (h : Fits Q A B D) (hx : 1 ≤ A.X) (hy : 1 ≤ Y)
    (hs : S ⊆ B.support) (hs' : S ⊆ D.support) (ht : ∀ p ∈ S, (p:ℝ) ≤ Y) :
    ErrorBound Q A B D S Y d 0 (evaluate B D) point := by
  intro f v c g w T hf hv hg hT hd
  have hv' : v 1 = ∏ j, Cross.residual Q j (g j) 0 := by
    simpa [Offset.num] using hv (fun _ => 0)
  change |MixedTransport.paired B D (WalkTrace.contract f 1) - c * v 1 * _| ≤ _
  rw [pad_walk h hf,hv',mul_assoc c,← mul_sub,abs_mul,pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_left
    (marks h hx hy (hT.trans hs) (hT.trans hs') (fun p hp => ht _ (hT hp)) hd hg) (abs_nonneg _)

theorem error_step (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : ErrorBound Q A B D S Y d k L R) :
    ErrorBound Q A B D S Y d (k+1) (push S a L) (push S a R) := by
  intro f v c g w T hf hv hg ht hd
  have hw : 0 ≤ ∏ j, w j := prod_nonneg fun j _ => budget_pos Q j (hg j)
  have hn := budget_nonneg Q A Y d
  have hc : 0 ≤ cost S d := by unfold cost; positivity
  rw [push_apply,push_apply,Finset.mul_sum,sum_mul,← sum_sub_distrib,pow_succ',mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_sum S T (d := d) (by omega))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * budget Q A Y d))))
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
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * budget Q A Y d))))
  change |a p| * _ ≤ |a p| * _ * _
  exact le_of_eq (by ring)

theorem error_iterate (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : ErrorBound Q A B D S Y d k L R) (i : ℕ) :
    ErrorBound Q A B D S Y d (k+i) (iterate S a i L) (iterate S a i R) := by
  induction i with
  | zero => exact h
  | succ i ih => exact error_step hs ha ih

theorem walk_estimate (hfit : Fits Q A B D) (hx : 1 ≤ A.X) (hy : 1 ≤ Y)
    (hs : S ⊆ B.support) (hs' : S ⊆ D.support) (ht : ∀ p ∈ S, (p:ℝ) ≤ Y)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ))
    {b : ℕ → ℝ} (hb : ∀ p ∈ S, |b p| ≤ 1/√(p:ℝ)) (i j : ℕ) :
    |MixedTransport.paired B D (WalkTrace.contract (insertPair S a b i j (mixedMain Q)) 1) -
      4*Lproduct Q * mixed S a b i j 1 * baseline Q A B D| ≤
      cost S (i+j) ^ (i+j) * (|4*Lproduct Q| * budget Q A Y (i+j)) := by
  have hA := hs.trans hfit.left
  have h := error_iterate hA hb (error_iterate hA ha
    (initial_estimate (d := i+j) hfit hx hy hs hs' ht) i) j
  have hv : Factors A univ (fun n => if n = 1 then 1 else 0) 1
      (fun j => Cross.residual Q j (start Q A j)) := by
    simp only [residual_initial]
    exact vacuum_factors A
  have he' := h _ _ _ _ (fun _ => 1) ∅ (factors Q A univ) hv
    (fun m => by simp [Budget]) (empty_subset _) (by simp)
  simp only [iterate_apply,prod_const_one,one_mul,Nat.zero_add] at he'
  rw [← insert_vacuum]
  exact he'

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
