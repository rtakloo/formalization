import QuadraticTwists.SquareShift

/-! # Factoring the offset coefficient of the square trace after Hecke steps -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Sieve HarmonicBox Sieve.SharpDiagonal TraceError Squarefree
open Sieve.MixedTransport WalkTrace
open scoped Classical

variable (A : Box)

def num (s : Finset A.Place) (e : A.Place → ℕ) := ∏ j ∈ s, j.val ^ e j

def Factors (s : Finset A.Place) (f : ℕ → ℝ) (c : ℝ) (g : A.Place → ℕ → ℝ) :=
  ∀ e, f (num A s e) = c * ∏ j ∈ s, g j (e j)

theorem outside {j : A.Place} {s : Finset A.Place} (hj : j ∉ s) (e : A.Place → ℕ) :
    j.val.Coprime (num A s e) := by
  apply Nat.Coprime.prod_right
  intro i hi
  exact ((Nat.coprime_primes (in_support A _ j.property) (in_support A _ i.property)).mpr
    fun h => hj ((Subtype.ext h : j = i).symm ▸ hi)).pow_right _

def initial (j : A.Place) (r : ℕ) := alpha A.J.D j.val ^ r * ((r:ℝ)+1)

theorem slope_factors (s : Finset A.Place) :
    Factors A s (WalkTrace.slope A.J) (4*cq A.J.D) (initial A) := by
  intro e
  induction s using Finset.induction_on with
  | empty => simp [num,WalkTrace.slope,alpha_one,tau]
  | @insert j s hj ih =>
    have ha (k : ℕ) : alpha A.J.D (j.val^k) = alpha A.J.D j.val ^ k := by
      induction k with
      | zero => simp [alpha_one]
      | succ k h => rw [pow_succ,pow_succ,SecondStart.alpha_mul,h]
    rw [show num A (insert j s) e = j.val ^ e j * num A s e from prod_insert hj,
      prod_insert hj,← mul_assoc, mul_right_comm,ih.symm]
    rw [WalkTrace.slope,WalkTrace.slope,SecondStart.alpha_mul,ha,
      tau_prime_power_mul (in_support A _ j.property) (outside A hj e),initial]
    ring

def hit (p : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  f (p*n) + if p ∣ n then f (n/p) else 0

def nextRow (g : ℕ → ℝ) (r : ℕ) := g (r+1) + if r = 0 then 0 else g (r-1)

variable {A} {s : Finset A.Place} {j : A.Place} {f : ℕ → ℝ} {c : ℝ} {g : A.Place → ℕ → ℝ}

theorem peel (h : Factors A (insert j s) f c g) (hj : j ∉ s) (r : ℕ) :
    Factors A s (fun n => f (j.val^r*n)) (c * g j r) g := by
  intro e
  have he := h (Function.update e j r)
  rw [num,prod_insert hj,prod_insert hj,Function.update_self] at he
  have hv : ∀ i ∈ s, Function.update e j r i = e i :=
    fun i hi => Function.update_of_ne (show i ≠ j from fun t => hj (t ▸ hi)) _ _
  simp only [prod_congr (s₁ := s) (s₂ := s) rfl
    (show ∀ i ∈ s, i.val ^ Function.update e j r i = i.val ^ e i by
      intro i hi; rw [hv i hi]),
    prod_congr (s₁ := s) (s₂ := s) rfl
    (show ∀ i ∈ s, g i (Function.update e j r i) = g i (e i) by
      intro i hi; rw [hv i hi])] at he
  exact he.trans (mul_assoc _ _ _).symm

theorem hit_factors (h : Factors A univ f c g) (j : A.Place) :
    Factors A univ (hit j.val f) c (Function.update g j (nextRow (g j))) := by
  intro e
  let S := univ.erase j
  have hj : j ∉ S := by simp [S]
  have hu : insert j S = univ := insert_erase (mem_univ j)
  have hh : Factors A (insert j S) f c g := hu.symm ▸ h
  have hv : ∀ i ∈ S, Function.update g j (nextRow (g j)) i (e i) = g i (e i) := by
    intro i hi
    rw [Function.update_of_ne (show i ≠ j from fun t => hj (t ▸ hi))]
  have heq (r : ℕ) : f (j.val^r * num A S e) = c * g j r * ∏ i ∈ S, g i (e i) := peel hh hj r e
  rw [← hu,show num A (insert j S) e = j.val ^ e j * num A S e from prod_insert hj,
    prod_insert hj,Function.update_self,prod_congr rfl hv,hit,nextRow,← mul_assoc,← pow_succ',
    heq]
  cases he : e j with
  | zero =>
    rw [pow_zero,one_mul,if_neg ((in_support A _ j.property).coprime_iff_not_dvd.mp
      (outside A hj e)),if_pos rfl]
    ring
  | succ r =>
    rw [pow_succ' j.val r,mul_assoc j.val,if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (in_support A _ j.property).pos,heq,
      if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    ring

def entry (D : Twist) (F : ℕ → ℝ) (m n : ℕ) :=
  alpha D m * alpha D n * ∑ b ∈ (m.gcd n).divisors, F (m/b*(n/b))

theorem entry_swap (D : Twist) (F : ℕ → ℝ) (m n : ℕ) :
    entry D F m n = entry D F n m := by
  rw [entry,entry,Nat.gcd_comm,mul_comm (alpha D m)]
  congr 1
  exact sum_congr rfl fun b _ => by rw [Nat.mul_comm]

theorem entry_one (D : Twist) (F : ℕ → ℝ) {p m : ℕ} (n : ℕ) (hc : p.Coprime m) :
    entry D F m (p*n) = alpha D p * entry D (fun r => F (p^1*r)) m n := by
  rw [entry,entry,hc.gcd_mul_left_cancel_right n,SecondStart.alpha_mul]
  simp only [Finset.mul_sum,pow_one]
  refine sum_congr rfl fun b hb => ?_
  rw [Nat.mul_div_assoc p (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1).2,
    mul_left_comm (m/b)]
  ring

theorem entry_two (D : Twist) (F : ℕ → ℝ) {p m : ℕ} (n : ℕ) (hp : Nat.Prime p)
    (hc : p.Coprime m) :
    entry D F (p*m) (p*n) = alpha D p ^ 2 *
      (entry D (fun r => F (p^2*r)) m n + entry D F m n) := by
  rw [entry,entry,entry,Nat.gcd_mul_left,divisors_split_prime hp
    (hc.of_dvd_right (Nat.gcd_dvd_left _ _)),SecondStart.alpha_mul D p m,
    SecondStart.alpha_mul D p n]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
  rw [Nat.mul_div_mul_left _ _ hp.pos,Nat.mul_div_mul_left _ _ hp.pos,
    Nat.mul_div_assoc p hx,Nat.mul_div_assoc p hy,
    show p*(m/b)*(p*(n/b)) = p^2*(m/b*(n/b)) by ring]
  ring

def block (x : ℝ) (v : ℕ → ℝ) : Block
  | false,false => v 0
  | true,true => x^2 * (v 2 + v 0)
  | _,_ => x * v 1

def blocks (A : Box) (g : A.Place → ℕ → ℝ) (j : A.Place) :=
  block (alpha A.J.D j.val) (g j)

theorem entries (m n : Divisor A.Place) (h : Factors A s f c g) :
    entry A.J.D f (partialNum A m s) (partialNum A n s) =
      c * ∏ i ∈ s, blocks A g i (m i) (n i) := by
  induction s using Finset.induction_on generalizing f c with
  | empty =>
    have he := h (fun _ => 0)
    simp [num] at he
    simp [entry,partialNum,alpha_one,he]
  | @insert j s hj ih =>
    have hnum (d : Divisor A.Place) : partialNum A d (insert j s) =
        (if d j then j.val else 1) * partialNum A d s := prod_insert hj
    have h0 : Factors A s f (c*g j 0) g := by
      intro e
      simpa using peel h hj 0 e
    rw [hnum,hnum,prod_insert hj]
    cases hm : m j <;> cases hn : n j <;> simp only [Bool.false_eq_true,if_false,if_true,
      one_mul,blocks,block]
    · rw [ih h0]; simp only [blocks,block]; ring
    · rw [entry_one _ _ _ (partial_coprime A m hj),ih (peel h hj 1)]
      simp only [blocks,block]; ring
    · rw [entry_swap,entry_one _ _ _ (partial_coprime A n hj),entry_swap,ih (peel h hj 1)]
      simp only [blocks,block]; ring
    · rw [entry_two _ _ _ (in_support A _ j.property) (partial_coprime A m hj),
        ih (peel h hj 2),ih h0]
      simp only [blocks,block]; ring

def changed (A : Box) (g : A.Place → ℕ → ℝ) (j : A.Place) :=
  join (transpose (inv (A.p j))) (join (blocks A g j) (inv (A.p j)))

theorem tensor_identity (h : Factors A univ f c g) :
    paired A A (WalkTrace.contract f 1) =
      c * Squarefree.form (changed A g) (cut A.p A.X) (cut A.p A.X) := by
  rw [show Squarefree.form (changed A g) (cut A.p A.X) (cut A.p A.X) =
    Squarefree.form (blocks A g) (sharp A.p A.X) (sharp A.p A.X) from
      (congruence _ _ _ _).symm]
  simp only [paired,WalkTrace.contract,one_mul,Squarefree.form,Finset.mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  have he := entries m n h
  rw [num_univ,num_univ] at he
  rw [← Finset.mul_sum,← Finset.mul_sum]
  change _ * entry A.J.D f (ix A m) (ix A n) = _
  rw [he,tensor]
  ring

end QuadraticTwists.Arithmetic.Joint.Offset
