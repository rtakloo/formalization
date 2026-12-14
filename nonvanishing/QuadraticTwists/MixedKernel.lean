import QuadraticTwists.SharpDiagonal
import QuadraticTwists.MixedCoeff

/-! # The mixed Hecke kernel on a common squarefree support

A prime dividing both monomials gives two terms in the Hecke relation.
The contraction contributes the constant 1 in the bottom right entry,
in addition to the mixed coefficient at the square of the prime.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree HarmonicBox Finset SharpDiagonal

namespace MixedKernel

def divisorSum (f : ℕ → ℝ) (m n : ℕ) :=
  ∑ b ∈ (m.gcd n).divisors, f (m/b*(n/b))

theorem divisorSum_comm (f : ℕ → ℝ) (m n : ℕ) :
    divisorSum f m n = divisorSum f n m := by
  rw [divisorSum,divisorSum,Nat.gcd_comm]
  exact sum_congr rfl fun b _ => by rw [Nat.mul_comm]

variable {f : ℕ → ℝ} (hf : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b)
    {p m n : ℕ}

include hf in
theorem divisorSum_right (hm : 0 < m) (hn : 0 < n)
    (h₁ : p.Coprime m) (h₂ : p.Coprime n) :
    divisorSum f m (p*n) = f p * divisorSum f m n := by
  rw [divisorSum,divisorSum,h₁.gcd_mul_left_cancel_right n,Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨_,hy,_,hc⟩ := reduced hm hn h₁ h₂ hb
  rw [Nat.mul_div_assoc p hy,mul_left_comm (m/b),hf hc]

include hf in
theorem divisorSum_both (hp : Nat.Prime p) (hm : 0 < m) (hn : 0 < n)
    (h₁ : p.Coprime m) (h₂ : p.Coprime n) :
    divisorSum f (p*m) (p*n) = (1+f (p^2)) * divisorSum f m n := by
  have hg := h₁.of_dvd_right (Nat.gcd_dvd_left m n)
  rw [divisorSum,divisorSum,Nat.gcd_mul_left,divisors_split_prime hp hg,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hx,hy,_,hc⟩ := reduced hm hn h₁ h₂ hb
  rw [Nat.mul_div_mul_left _ _ hp.pos,Nat.mul_div_mul_left _ _ hp.pos,
    Nat.mul_div_assoc p hx,Nat.mul_div_assoc p hy,
    show p*(m/b)*(p*(n/b)) = p^2*(m/b*(n/b)) by ring,hf (hc.pow_left 2)]
  ring

def block (x y : ℝ) : Block
  | false,false => 1
  | false,true => y*(x+y)
  | true,false => x*(x+y)
  | true,true => x*y*(1+(x^2+x*y+y^2))

def signedBlock (p e : ℝ) : Block
  | false,false => 1
  | true,true => (1+(p+2)*e)/p^2
  | _,_ => (1+e)/p

theorem block_eq {x y p : ℝ} (hp : 1 < p) (hx : x^2 = 1/p) (hy : y^2 = 1/p) :
    block x y = signedBlock p (p*(x*y)) := by
  have h : p ≠ 0 := by linarith
  funext a b
  cases a <;> cases b <;> simp only [block,signedBlock]
  · rw [show y*(x+y) = x*y + y^2 by ring,hy]
    field_simp
    ring
  · rw [show x*(x+y) = x*y + x^2 by ring,hx]
    field_simp
    ring
  · rw [show x*y*(1+(x^2+x*y+y^2)) = x*y*(1+x^2+y^2)+x^2*y^2 by ring,hx,hy]
    field_simp
    ring

theorem expansion (A : Box) (X Y : Twist) (m n : Divisor A.Place) (s : Finset A.Place) :
    alpha X (partialNum A m s) * alpha Y (partialNum A n s) *
      divisorSum (crossCoeff X Y) (partialNum A m s) (partialNum A n s) =
    ∏ j ∈ s, block (alpha X j.val) (alpha Y j.val) (m j) (n j) := by
  induction s using Finset.induction_on with
  | empty => simp [partialNum,divisorSum,alpha_one,crossCoeff_one]
  | @insert j s hj ih =>
    have hp := in_support A _ j.property
    have hm := partial_pos A m s
    have hn := partial_pos A n s
    have h₁ := partial_coprime A m hj
    have h₂ := partial_coprime A n hj
    have hnum (d : Divisor A.Place) : partialNum A d (insert j s) =
        (if d j then j.val else 1) * partialNum A d s :=
      prod_insert hj
    rw [prod_insert hj,← ih,hnum,hnum]
    cases h : m j <;> cases h' : n j <;>
      simp only [Bool.false_eq_true,if_false,if_true,one_mul,block]
    · rw [SecondStart.alpha_mul Y j.val,
        divisorSum_right (crossCoeff_coprime X Y) hm hn h₁ h₂,crossCoeff_prime X Y hp]
      ring
    · rw [SecondStart.alpha_mul X j.val,divisorSum_comm,
        divisorSum_right (crossCoeff_coprime X Y) hn hm h₂ h₁,crossCoeff_prime X Y hp,
        divisorSum_comm]
      ring
    · rw [SecondStart.alpha_mul X j.val,SecondStart.alpha_mul Y j.val,
        divisorSum_both (crossCoeff_coprime X Y) hp hm hn h₁ h₂,crossCoeff_square X Y hp]
      ring

end MixedKernel

open MixedKernel

/-- The unramified hypotheses on the two twists are needed only in passing
from the raw local blocks to the symmetric signed blocks. -/
theorem cross_kernel (A : Box) (X Y : Twist)
    (hx : ∀ j : A.Place, alpha X j.val ^ 2 = 1 / A.p j)
    (hy : ∀ j : A.Place, alpha Y j.val ^ 2 = 1 / A.p j)
    (m n : Divisor A.Place) :
    alpha X (ix A m) * alpha Y (ix A n) *
      (∑ b ∈ (Nat.gcd (ix A m) (ix A n)).divisors,
        crossCoeff X Y (ix A m / b * (ix A n / b))) =
    ∏ j : A.Place, signedBlock (A.p j) (A.p j * (alpha X j.val * alpha Y j.val))
      (m j) (n j) := by
  rw [← num_univ,← num_univ]
  refine (MixedKernel.expansion A X Y m n univ).trans (prod_congr rfl fun j _ => ?_)
  rw [block_eq (A.prime_gt j) (hx j) (hy j)]

end QuadraticTwists.Arithmetic.Sieve
