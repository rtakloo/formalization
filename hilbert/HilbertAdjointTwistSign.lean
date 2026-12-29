import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Manuscript v1.tex §22, lines 5096–5109 (proof of Corollary
`rational`): "All other finite signs are positive. The product of the
finite signs is `sgn D` by evaluating the global character at `-1`."

Write the fundamental discriminant as `D = 2^α u` with `u` odd and
squarefree (`α = 0` and `u ≡ 1 mod 4`, or `α = 2` and `u ≡ 3 mod 4`, or
`α = 3`). The local component of `χ_D` at an odd prime `p ∣ D` takes the
value `(-1/p) = (-1)^((p-1)/2) = χ₄(p)` at `-1`, and the component at `2`
takes the value `(D,-1)_2 = (-1)^((u-1)/2) = χ₄(u)` (which is `1` when
`2` is unramified). With Mathlib's character `ZMod.χ₄` the product of
these local values is proved to be `sgn D`, and the global sign condition
`(-1)^(K/2) ∏ = 1` is proved equivalent to `(-1)^(K/2) D > 0`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset

/-- The values at `-1` of the local components of `χ_D` at `2` and at the odd primes of `D`
multiply to the sign of `D` (here for the odd part `u`). -/
theorem neg_one_local_product (u : ℤ) (hodd : Odd u) (hsq : Squarefree u.natAbs) :
    ZMod.χ₄ (u : ZMod 4) * ∏ p ∈ u.natAbs.primeFactors, ZMod.χ₄ (p : ZMod 4) =
      Int.sign u := by
  have hp : ∏ p ∈ u.natAbs.primeFactors, ZMod.χ₄ (p : ZMod 4) =
      ZMod.χ₄ ((u.natAbs : ℕ) : ZMod 4) := by
    rw [← map_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  rw [hp]
  obtain ⟨k,rfl⟩ := hodd
  have h4 : (2*k+1) % 4 = 1 ∨ (2*k+1) % 4 = 3 := by omega
  rcases h4 with h | h <;> rcases le_or_lt 0 k with hk | hk
  · rw [ZMod.χ₄_int_one_mod_four h,
      ZMod.χ₄_nat_one_mod_four (by omega : (2*k+1).natAbs % 4 = 1),
      Int.sign_eq_one_of_pos (by omega)]
    norm_num
  · rw [ZMod.χ₄_int_one_mod_four h,
      ZMod.χ₄_nat_three_mod_four (by omega : (2*k+1).natAbs % 4 = 3),
      Int.sign_eq_neg_one_of_neg (by omega)]
    norm_num
  · rw [ZMod.χ₄_int_three_mod_four h,
      ZMod.χ₄_nat_three_mod_four (by omega : (2*k+1).natAbs % 4 = 3),
      Int.sign_eq_one_of_pos (by omega)]
    norm_num
  · rw [ZMod.χ₄_int_three_mod_four h,
      ZMod.χ₄_nat_one_mod_four (by omega : (2*k+1).natAbs % 4 = 1),
      Int.sign_eq_neg_one_of_neg (by omega)]
    norm_num

/-- Corollary `rational`: for `D = 2^α u` the global sign `(-1)^(K/2)` times the product of
the finite signs is `1` exactly when `(-1)^(K/2) D > 0`. -/
theorem rational_sign_condition (α m : ℕ) (u : ℤ) (hodd : Odd u)
    (hsq : Squarefree u.natAbs) :
    (-1)^m * (ZMod.χ₄ (u : ZMod 4) * ∏ p ∈ u.natAbs.primeFactors, ZMod.χ₄ (p : ZMod 4)) = 1 ↔
      0 < (-1)^m * (2^α * u) := by
  have hs : Int.sign u = Int.sign (2^α * u) := by
    rw [Int.sign_mul,Int.sign_eq_one_of_pos (pow_pos (by norm_num : (0:ℤ) < 2) α),one_mul]
  rw [neg_one_local_product u hodd hsq,hs]
  generalize (2:ℤ)^α * u = D
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow,one_mul,one_mul]
    exact Int.sign_eq_one_iff_pos
  · rw [h.neg_one_pow,neg_one_mul,neg_one_mul,neg_eq_iff_eq_neg,Int.sign_eq_neg_one_iff_neg]
    constructor <;> intro h' <;> linarith

end QuadraticTwists.Hilbert.Hecke
