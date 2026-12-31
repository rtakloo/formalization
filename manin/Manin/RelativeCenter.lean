import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-! Lemma 9.1, Step 1. An alternative local calculation at the center
of the one-parameter curve at infinity. Fractions have common denominator
Q. The numerator of the character survives reduction on every pair
of components of the polar divisor of that character. -/

namespace Manin

variable {K R S I : Type*} [Field K] [CommRing R] [Algebra K R]

theorem relative_center_coeff {A P q r : R} {a b : K}
    (hP : ∀ x y : R, P ≠ q*x + r*y)
    (ha : q ∣ A - algebraMap K R a * P)
    (hb : r ∣ A - algebraMap K R b * P) : a = b := by
  by_contra h
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  let t := algebraMap K R ((b-a)⁻¹)
  have ht : (algebraMap K R b - algebraMap K R a) * t = 1 := by
    unfold t
    rw [← map_sub,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm h)),map_one]
  apply hP (x*t) (-(y*t))
  calc
    P = P * ((algebraMap K R b - algebraMap K R a) * t) := by rw [ht,mul_one]
    _ = ((A - algebraMap K R a * P) - (A - algebraMap K R b * P)) * t := by ring
    _ = _ := by rw [hx,hy]; ring

variable [Fintype I] [DecompositionMonoid R]

theorem relative_center_common (K : Type*) [Field K] [Algebra K R]
    {A P : R} {q : I → R} (hp : Pairwise fun i j => IsRelPrime (q i) (q j))
    (hP : ∀ i j, i ≠ j → ∀ x y : R, P ≠ q i*x + q j*y)
    (h : ∀ i, ∃ a : K, q i ∣ A - algebraMap K R a * P) :
    ∃ a : K, (∏ i, q i) ∣ A - algebraMap K R a * P := by
  classical
  choose a ha using h
  by_cases hi : Nonempty I
  · obtain ⟨i⟩ := hi
    refine ⟨a i,Fintype.prod_dvd_of_isRelPrime hp ?_⟩
    intro j
    by_cases e : i = j
    · subst j; exact ha i
    rw [relative_center_coeff (hP i j e) (ha i) (ha j)]
    exact ha j
  · exact ⟨0,Fintype.prod_dvd_of_isRelPrime hp (fun i => (hi ⟨i⟩).elim)⟩

variable [CommRing S] [IsDomain S]

theorem relative_center_pole (K : Type*) [Field K] [Algebra K R]
    {A P : R} {q : I → R} (hp : Pairwise fun i j => IsRelPrime (q i) (q j))
    (hP : ∀ i j, i ≠ j → ∀ x y : R, P ≠ q i*x + q j*y)
    (pull : R →+* S) (s lead : S) (hs : ¬ s ∣ lead)
    (hQ : pull (∏ i, q i) ≠ 0) (hh : pull P = pull (∏ i, q i))
    (hf : s * pull A = lead * pull (∏ i, q i)) :
    ∃ i, ∀ a : K, ¬ q i ∣ A - algebraMap K R a * P := by
  by_contra! ha
  obtain ⟨a,b,hb⟩ := relative_center_common K hp hP ha
  have he := congrArg pull hb
  rw [map_sub,map_mul,hh,map_mul] at he
  apply hs
  refine ⟨pull (algebraMap K R a) + pull b,?_⟩
  apply mul_right_cancel₀ hQ
  rw [← hf, mul_assoc]
  apply congrArg (s * ·)
  rw [sub_eq_iff_eq_add.mp he]
  ring

end Manin
