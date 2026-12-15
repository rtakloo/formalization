import QuadraticTwists.CrossPad
import QuadraticTwists.MixedIdentity

/-! Restore a common prime list without identifying the two forbidden sets. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Squarefree HarmonicBox Finset MixedKernel

variable {S : Finset ℕ}

def partialNum (m : Divisor ↥S) (s : Finset ↥S) := ∏ j ∈ s, if m j then j.val else 1

theorem partial_pos (hS : ∀ p ∈ S, Nat.Prime p) (m : Divisor ↥S) (s : Finset ↥S) : 0 < partialNum m s := by
  refine prod_pos fun j _ => ?_
  split
  · exact (hS _ j.property).pos
  · exact Nat.one_pos

theorem partial_coprime (hS : ∀ p ∈ S, Nat.Prime p) (m : Divisor ↥S) {j : ↥S} {s : Finset ↥S} (hj : j ∉ s) :
    j.val.Coprime (partialNum m s) := by
  apply Nat.Coprime.prod_right
  intro i hi
  split
  · apply (Nat.coprime_primes (hS _ j.property) (hS _ i.property)).mpr
    exact fun h => hj ((Subtype.ext h : j = i).symm ▸ hi)
  · exact Nat.coprime_one_right _

theorem expansion (hS : ∀ p ∈ S, Nat.Prime p) (X Y : Twist) (m n : Divisor ↥S) (s : Finset ↥S) :
    alpha X (partialNum m s) * alpha Y (partialNum n s) *
      divisorSum (crossCoeff X Y) (partialNum m s) (partialNum n s) =
    ∏ j ∈ s, block (alpha X j.val) (alpha Y j.val) (m j) (n j) := by
  induction s using Finset.induction_on with
  | empty => simp [partialNum,divisorSum,alpha_one,crossCoeff_one]
  | @insert j s hj ih =>
    have hp := hS _ j.property
    have hm := partial_pos hS m s
    have hn := partial_pos hS n s
    have h₁ := partial_coprime hS m hj
    have h₂ := partial_coprime hS n hj
    have hnum (d : Divisor ↥S) : partialNum d (insert j s) =
        (if d j then j.val else 1) * partialNum d s :=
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


theorem unit_or_false (A : Box) (ha : A.support ⊆ S) (m : Divisor A.Place) (j : ↥S)
    (hm : pad A ha m j = true) : alpha A.J.D j.val ^ 2 = 1 / (j.val:ℝ) := by
  have hj : j.val ∈ A.support := by
    by_contra hn
    simp [pad,hn] at hm
  exact SharpDiagonal.alpha_support A ⟨j.val,hj⟩

theorem restricted {x y p : ℝ} (hp : 1 < p) (m n : Bool)
    (hx : m = true → x^2 = 1/p) (hy : n = true → y^2 = 1/p) :
    block x y m n = signedBlock p (p*(x*y)) m n := by
  have h : p ≠ 0 := by linarith
  cases m <;> cases n
  · rfl
  · simp only [block,signedBlock]
    rw [show y*(x+y) = x*y+y^2 by ring,hy rfl]
    field_simp
    ring
  · simp only [block,signedBlock]
    rw [show x*(x+y) = x*y+x^2 by ring,hx rfl]
    field_simp
    ring
  · rw [block_eq hp (hx rfl) (hy rfl)]

def productValue (R : Pair) (p : ℕ) := (p:ℝ) * (alpha R.D₁ p * alpha R.D₂ p)

theorem common (R : Pair) (P : Finset ℕ) (a : ℝ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : (box (Joint.first R) P a).support ⊆ S)
    (hb : (box (Joint.second R) P a).support ⊆ S)
    (w : Divisor (box (Joint.first R) P a).Place → ℝ)
    (v : Divisor (box (Joint.second R) P a).Place → ℝ) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    CrossTransport.paired A B w v (MixedTransport.kernel R) =
      ∑ m, ∑ n, w m * v n * ∏ j : ↥S, MixedSeries.entry j.val (productValue R j.val)
        (pad A ha m j) (pad B hb n j) := by
  intro A B
  have hgt (j : ↥S) : 1 < prime j := by unfold prime; exact_mod_cast (hS _ j.property).one_lt
  have ht := cross_transform prime (fun j : ↥S => productValue R j.val) hgt
    (extend A ha w) (extend B hb v)
  refine Eq.trans ?_ (ht.trans ?_)
  · unfold CrossTransport.paired
    refine Fintype.sum_of_injective _ (pad_inj A ha) _ _ ?_ ?_
    · intro m hm
      simp [coeff_off A ha w hm]
    intro m
    refine Fintype.sum_of_injective _ (pad_inj B hb) _ _ ?_ ?_
    · intro n hn
      simp [coeff_off B hb v hn]
    intro n
    rw [pad_coeff,pad_coeff]
    congr 1
    have he := expansion hS R.D₁ R.D₂ (pad A ha m) (pad B hb n) univ
    unfold partialNum at he
    change alpha R.D₁ (num (pad A ha m)) * alpha R.D₂ (num (pad B hb n)) *
      divisorSum _ (num (pad A ha m)) (num (pad B hb n)) = _ at he
    rw [num_pad,num_pad] at he
    exact he.trans (prod_congr rfl fun j _ => restricted (hgt j) _ _
      (unit_or_false A ha m j) (unit_or_false B hb n j))
  · symm
    refine Fintype.sum_of_injective _ (pad_inj A ha) _ _ ?_ ?_
    · intro m hm
      simp [extend_off A ha w hm]
    intro m
    refine Fintype.sum_of_injective _ (pad_inj B hb) _ _ ?_ ?_
    · intro n hn
      simp [extend_off B hb v hn]
    intro n
    rw [extend_pad,extend_pad]
    rfl

end QuadraticTwists.Arithmetic.Sieve.CrossPad
