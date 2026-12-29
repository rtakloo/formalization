import HilbertAdjointTwistSign
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-! Manuscript v1.tex §30, lines 7062–7068, the example after Corollary
`allpatterns`. Level `11`. For `D = 5` one has `χ_5(11) = 1`, the twist
is unramified at `11`, and by (clas) the root number is
`i^K χ_5(-11) η = i^K η`: for `4 ∣ K` the positive Atkin–Lehner
eigenspace has positive sign, for `K ≡ 2 mod 4` the negative one. For
`D = -11` the twist is ramified at `11`, the local sign there does not
depend on `η`, and the root number `i^K sgn D` is positive exactly for
`K ≡ 2 mod 4`, in both eigenspaces. Here `m = K/2`, `χ_5(11)` is the
Jacobi symbol, and the finite signs at the primes of `D` are the local
values at `-1` of HilbertAdjointTwistSign. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset

theorem level_eleven_five (m : ℕ) (η : ℤ) (hη : η = 1 ∨ η = -1) :
    (-1)^m * (ZMod.χ₄ ((5:ℤ) : ZMod 4) *
        ∏ p ∈ (5:ℤ).natAbs.primeFactors, ZMod.χ₄ (p : ZMod 4)) * (η * jacobiSym 5 11) = 1 ↔
      (Even m ∧ η = 1) ∨ (Odd m ∧ η = -1) := by
  have sq : Squarefree (5:ℤ).natAbs := by
    have : (5:ℤ).natAbs = 5 := by norm_num
    rw [this]
    exact (by norm_num : Nat.Prime 5).prime.squarefree
  have j : jacobiSym 5 11 = 1 := by norm_num
  rw [neg_one_local_product 5 ⟨2,by norm_num⟩ sq,j,
    Int.sign_eq_one_of_pos (by norm_num),mul_one,mul_one]
  rcases Nat.even_or_odd m with h | h <;> rcases hη with rfl | rfl
  · simp [h.neg_one_pow,h]
  · simp [h.neg_one_pow,h]
  · have : ¬ Even m := Nat.not_even_iff_odd.mpr h
    simp [h.neg_one_pow,h,this]
  · have : ¬ Even m := Nat.not_even_iff_odd.mpr h
    simp [h.neg_one_pow,h,this]

theorem level_eleven_minus_eleven (m : ℕ) :
    (-1)^m * (ZMod.χ₄ ((-11:ℤ) : ZMod 4) *
        ∏ p ∈ (-11:ℤ).natAbs.primeFactors, ZMod.χ₄ (p : ZMod 4)) = 1 ↔ Odd m := by
  have sq : Squarefree (-11:ℤ).natAbs := by
    have : (-11:ℤ).natAbs = 11 := by norm_num
    rw [this]
    exact (by norm_num : Nat.Prime 11).prime.squarefree
  rw [rational_sign_condition 0 m (-11) ⟨-6,by norm_num⟩ sq]
  rcases Nat.even_or_odd m with h | h
  · have : ¬ Odd m := Nat.not_odd_iff_even.mpr h
    simp [h.neg_one_pow,this]
  · simp [h.neg_one_pow,h]

end QuadraticTwists.Hilbert.Hecke
