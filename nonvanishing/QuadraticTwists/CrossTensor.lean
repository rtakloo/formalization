import QuadraticTwists.SquareGaussian

/-! # The unequal-character tensor along Hecke walks in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Cross
open Finset Real Sieve HarmonicBox Sieve.SharpDiagonal TraceError Squarefree
open Sieve.MixedTransport
open Offset (Factors num outside peel)
open scoped Classical

def start (R : Pair) (A : Box) (j : A.Place) (k : ℕ) :=
  crossCoeff R.D₁ R.D₂ (j.val^k)

theorem factors (R : Pair) (A : Box) (s : Finset A.Place) :
    Factors A s (mixedMain R) (4*Lproduct R) (start R A) := by
  intro e
  rw [mixedMain_eq]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp [Offset.num,crossCoeff_one]
  | @insert j s hj ih =>
    rw [show num A (insert j s) e = j.val ^ e j * num A s e from prod_insert hj,
      prod_insert hj,crossCoeff_coprime _ _ ((outside A hj e).pow_left _),ih]
    rfl

variable {A : Box} {s : Finset A.Place} {f : ℕ → ℝ} {c : ℝ} {g : A.Place → ℕ → ℝ}

def entry (D E : Twist) (F : ℕ → ℝ) (m n : ℕ) :=
  alpha D m * alpha E n * ∑ b ∈ (m.gcd n).divisors, F (m/b*(n/b))

theorem entry_swap (D E : Twist) (F : ℕ → ℝ) (m n : ℕ) :
    entry D E F m n = entry E D F n m := by
  rw [entry,entry,Nat.gcd_comm,mul_comm (alpha D m)]
  congr 1
  exact sum_congr rfl fun b _ => by rw [Nat.mul_comm]

theorem entry_one (D E : Twist) (F : ℕ → ℝ) {p m : ℕ} (n : ℕ) (hc : p.Coprime m) :
    entry D E F m (p*n) = alpha E p * entry D E (fun r => F (p^1*r)) m n := by
  rw [entry,entry,hc.gcd_mul_left_cancel_right n,SecondStart.alpha_mul]
  simp only [Finset.mul_sum,pow_one]
  refine sum_congr rfl fun b hb => ?_
  rw [Nat.mul_div_assoc p (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1).2,
    mul_left_comm (m/b)]
  ring

theorem entry_two (D E : Twist) (F : ℕ → ℝ) {p m : ℕ} (n : ℕ) (hp : Nat.Prime p)
    (hc : p.Coprime m) :
    entry D E F (p*m) (p*n) = alpha D p * alpha E p *
      (entry D E (fun r => F (p^2*r)) m n + entry D E F m n) := by
  rw [entry,entry,entry,Nat.gcd_mul_left,divisors_split_prime hp
    (hc.of_dvd_right (Nat.gcd_dvd_left _ _)),SecondStart.alpha_mul D p m,
    SecondStart.alpha_mul E p n]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
  rw [Nat.mul_div_mul_left _ _ hp.pos,Nat.mul_div_mul_left _ _ hp.pos,
    Nat.mul_div_assoc p hx,Nat.mul_div_assoc p hy,
    show p*(m/b)*(p*(n/b)) = p^2*(m/b*(n/b)) by ring]
  ring

def block (x y : ℝ) (v : ℕ → ℝ) : Block
  | false,false => v 0
  | true,true => x*y * (v 2 + v 0)
  | true,false => x * v 1
  | false,true => y * v 1

def blocks (R : Pair) (A : Box) (g : A.Place → ℕ → ℝ) (j : A.Place) :=
  block (alpha R.D₁ j.val) (alpha R.D₂ j.val) (g j)

theorem entries (R : Pair) (m n : Divisor A.Place) (h : Factors A s f c g) :
    entry R.D₁ R.D₂ f (partialNum A m s) (partialNum A n s) =
      c * ∏ i ∈ s, blocks R A g i (m i) (n i) := by
  induction s using Finset.induction_on generalizing f c with
  | empty =>
    have he := h (fun _ => 0)
    simp [Offset.num] at he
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
    · rw [entry_one _ _ _ _ (partial_coprime A m hj),ih (peel h hj 1)]
      simp only [blocks,block]; ring
    · rw [entry_swap,entry_one _ _ _ _ (partial_coprime A n hj),entry_swap,ih (peel h hj 1)]
      simp only [blocks,block]; ring
    · rw [entry_two _ _ _ _ (in_support A _ j.property) (partial_coprime A m hj),
        ih (peel h hj 2),ih h0]
      simp only [blocks,block]; ring

def changed (R : Pair) (A : Box) (g : A.Place → ℕ → ℝ) (j : A.Place) :=
  join (transpose (inv (A.p j))) (join (blocks R A g j) (inv (A.p j)))

def common (R : Pair) (A : Box) (f : ℕ → ℝ) :=
  ∑ m, ∑ n, sharp A.p A.X m * sharp A.p A.X n *
    entry R.D₁ R.D₂ f (ix A m) (ix A n)

theorem transport (R : Pair) (P : Finset ℕ) (a : ℝ)
    (h₁ : forbidden (first R) P = P) (h₂ : forbidden (second R) P = P) (f : ℕ → ℝ) :
    let A := box (first R) P a
    let B := box (second R) P a
    paired A B (WalkTrace.contract f 1) = common R A f := by
  intro A B
  let w (U : Finset ℕ) := fun j : ↥U => (j.val : ℝ)
  let u (U : Finset ℕ) (n : Divisor ↥U) := encode U (fun j => if n j then 1 else 0)
  let h (U : Finset ℕ) := ∑ m, ∑ n, sharp A.p A.X m * sharp (w U) A.X n *
    entry R.D₁ R.D₂ f (ix A m) (u U n)
  simp only [paired,WalkTrace.contract,one_mul]
  exact congrArg h (mixed_support R P a h₁ h₂)

theorem tensor_identity (R : Pair) (h : Factors A univ f c g) :
    common R A f = c * Squarefree.form (changed R A g) (cut A.p A.X) (cut A.p A.X) := by
  rw [show Squarefree.form (changed R A g) (cut A.p A.X) (cut A.p A.X) =
    Squarefree.form (blocks R A g) (sharp A.p A.X) (sharp A.p A.X) from
      (congruence _ _ _ _).symm]
  simp only [common,Squarefree.form,Finset.mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  have he := entries R m n h
  rw [num_univ,num_univ] at he
  rw [he,tensor]
  ring

/-- The common support avoids both conductors. -/
structure Good (R : Pair) (A : Box) : Prop where
  left : ∀ j : A.Place, alpha R.D₁ j.val ^ 2 = 1 / A.p j
  right : ∀ j : A.Place, alpha R.D₂ j.val ^ 2 = 1 / A.p j

theorem good_box (R : Pair) (P : Finset ℕ) (a : ℝ)
    (h₁ : forbidden (first R) P = P) (h₂ : forbidden (second R) P = P) :
    Good R (box (first R) P a) :=
  ⟨alpha_support _, mixed_square_support _ _ (mixed_support R P a h₁ h₂)⟩

theorem untouched {R : Pair} (h : Good R A) (j : A.Place) :
    changed R A (start R A) j = MixedSeries.entry (A.p j) (MixedDiagonal.ψ R j.val) := by
  have he : blocks R A (start R A) j =
      MixedKernel.block (alpha R.D₁ j.val) (alpha R.D₂ j.val) := by
    have hp := in_support A _ j.property
    funext a b
    cases a <;> cases b <;> simp [blocks,block,start,crossCoeff_one,crossCoeff_prime _ _ hp,
      crossCoeff_square _ _ hp,MixedKernel.block,add_comm]
  rw [changed,he,MixedKernel.block_eq (A.prime_gt j) (h.left j) (h.right j),
    mixed_local_sign R A,cross_local (A.prime_gt j)]

end QuadraticTwists.Arithmetic.Joint.Cross
