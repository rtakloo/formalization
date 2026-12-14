import QuadraticTwists.SlopeRows

/-! # Summation of the marked offset forms along all short prime walks -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve HarmonicBox PrimeMoment WalkTrace MixedTransport
open scoped Classical

abbrev Functional := (ℕ → ℝ) →ₗ[ℝ] ℝ

def evaluate (A : Box) : Functional where
  toFun f := paired A A (contract f 1)
  map_add' f g := by
    simp only [paired,contract,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r f := by
    simp only [paired,contract,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (S : Finset ℕ) (a : ℕ → ℝ)

def push (L : Functional) : Functional where
  toFun f := L (step S a f)
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext n
    simp only [step,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> ring
  map_smul' r f := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext n
    simp only [step,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by split <;> ring

theorem push_apply (L : Functional) (f : ℕ → ℝ) :
    push S a L f = ∑ p ∈ S, a p * L (hit p f) := by
  have h : step S a f = ∑ p ∈ S, a p • hit p f := by
    funext n
    simp [step,Finset.sum_apply,hit]
  change L (step S a f) = _
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul]

def cost (d : ℕ) := 768 * ((∑ p ∈ S, 1/(p:ℝ)) + (d:ℝ))

def price (T : Finset ℕ) (p : ℕ) := 768 * (1/(p:ℝ) + if p ∈ T then 1 else 0)

theorem cost_sum (T : Finset ℕ) {d : ℕ} (ht : T.card ≤ d) :
    (∑ p ∈ S, price T p) ≤ cost S d := by
  simp only [price,cost,← Finset.mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (S.filter (· ∈ T)).card ≤ d :=
    (card_le_card (show S.filter (· ∈ T) ⊆ T from fun _ h => (mem_filter.mp h).2)).trans ht
  gcongr

variable {S a} {A : Box} {d k : ℕ} {L : Functional}

theorem charge_bound (j : A.Place) (T : Finset ℕ) (ha : |a j.val| ≤ 1/√(A.p j)) :
    |a j.val| * charge j T ≤ price T j.val := by
  have hp := zero_lt_one.trans_le (root_ge j)
  have hj := zero_lt_one.trans (A.prime_gt j)
  unfold charge price
  change _ ≤ 768 * (1/A.p j + _)
  split
  · apply (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 3 * √(A.p j))).trans
    rw [mul_left_comm,one_div,inv_mul_cancel₀ hp.ne']
    have : 0 ≤ 1/A.p j := by positivity
    linarith
  · apply (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 768 / √(A.p j))).trans
    rw [div_mul_div_comm,← sq,sq_sqrt (by positivity),add_zero]
    exact le_of_eq (by ring)

def Controlled (A : Box) (S : Finset ℕ) (d k : ℕ) (L : Functional) :=
  ∀ (f : ℕ → ℝ) (c : ℝ) (g : A.Place → ℕ → ℝ) (w : A.Place → ℝ) (T : Finset ℕ),
    Factors A univ f c g → (∀ j, Budget j (g j) (w j) T) → T.card + k ≤ d →
      |L f| ≤ cost S d ^ k * (|c| * ((∏ j, w j) * A.normalizer))

theorem push_control (hx : 1 ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : Controlled A S d k L) :
    Controlled A S d (k+1) (push S a L) := by
  intro f c g w T hf hg ht
  have hw : 0 ≤ ∏ j, w j := prod_nonneg fun j _ => budget_pos j (hg j)
  have hn := A.normalizer_pos hx
  have hc : 0 ≤ cost S d := by unfold cost; positivity
  rw [push_apply,pow_succ',mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_sum S T (d := d) (by omega))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * A.normalizer))))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  let j : A.Place := ⟨p,hs hp⟩
  have hb := h _ _ _ _ _ (hit_factors hf j) (update_budget j hg)
    (by have := card_insert_le j.val T; omega)
  have he : (∏ i, Function.update w j (charge j T * w j) i) = charge j T * ∏ i, w i := by
    rw [prod_update_of_mem (mem_univ j),sdiff_singleton_eq_erase,
      mul_assoc,mul_prod_erase _ _ (mem_univ j)]
  rw [he] at hb
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (charge_bound (a := a) j T (ha p hp))
    (by positivity : 0 ≤ cost S d ^ k * (|c| * ((∏ j, w j) * A.normalizer))))
  change |a p| * _ ≤ |a p| * _ * _
  exact le_of_eq (by ring)

def iterate (S : Finset ℕ) (a : ℕ → ℝ) : ℕ → Functional → Functional
  | 0, L => L
  | i+1, L => push S a (iterate S a i L)

theorem iterate_apply (i : ℕ) (f : ℕ → ℝ) :
    iterate S a i L f = L (WalkTrace.act S a i f) := by
  have he (k : ℕ) (u : ℕ → ℝ) : WalkTrace.act S a k (step S a u) = step S a (WalkTrace.act S a k u) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [WalkTrace.act,ih,WalkTrace.act]
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    change iterate S a i L (step S a f) = _
    rw [ih,he,WalkTrace.act]

theorem iterate_control (hx : 1 ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) (h : Controlled A S d k L) (i : ℕ) :
    Controlled A S d (k+i) (iterate S a i L) := by
  induction i with
  | zero => exact h
  | succ i ih => exact push_control hx hs ha ih

theorem walk_bound (hx : 1 ≤ A.X) (hs : S ⊆ A.support)
    (ha : ∀ p ∈ S, |a p| ≤ 1/√(p:ℝ)) {b : ℕ → ℝ} (hb : ∀ p ∈ S, |b p| ≤ 1/√(p:ℝ))
    (i j : ℕ) :
    |paired A A (contract (insertPair S a b i j (WalkTrace.slope A.J)) 1)| ≤
      cost S (i+j) ^ (i+j) * (|4 * TraceError.cq A.J.D| * A.normalizer) := by
  have h : Controlled A S (i+j) 0 (evaluate A) := by
    intro f c g w T hf hg _
    rw [pow_zero,one_mul]
    exact budget_form hf hg
  have ht := iterate_control hx hs hb (iterate_control hx hs ha h i) j
  have he := ht _ _ _ (fun _ => 1) ∅ (slope_factors A univ)
    (fun m => by simp [Budget]) (by simp)
  simp only [iterate_apply,prod_const_one,one_mul,Nat.zero_add] at he
  exact he

end QuadraticTwists.Arithmetic.Joint.Offset
