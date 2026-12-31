import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Ring

/-! Example 9.3. A square in a quadratic extension that comes from
the ground field has one of two possible square classes there. -/
namespace Manin
open Polynomial IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {a b : F} {x : E}

theorem biquad_root_integral (hx : x ^ 2 = algebraMap F E a) : IsIntegral F x := by
  refine ⟨X ^ 2 - C a,monic_X_pow_sub_C _ two_ne_zero,?_⟩
  change aeval x (X ^ 2 - C a) = 0
  rw [map_sub,aeval_X_pow,aeval_C,hx,sub_self]

theorem biquad_root_minpoly (hx : x ^ 2 = algebraMap F E a) (ha : ¬ IsSquare a) :
    minpoly F x = X ^ 2 - C a := by
  have hi : Irreducible (X ^ 2 - C a) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two fun z hz =>
      ha ((isSquare_iff_exists_sq a).mpr ⟨z,hz.symm⟩)
  exact (minpoly.eq_of_irreducible_of_monic hi (x := x)
    (by rw [map_sub,aeval_X_pow,aeval_C,hx,sub_self])
    (monic_X_pow_sub_C _ two_ne_zero)).symm

theorem biquad_simple_two (hx : x ^ 2 = algebraMap F E a) (ha : ¬ IsSquare a) :
    Module.finrank F (adjoin F {x}) = 2 := by
  rw [adjoin.finrank (biquad_root_integral hx),biquad_root_minpoly hx ha,
    natDegree_X_pow_sub_C]

theorem biquad_simple_one (hx : x ^ 2 = algebraMap F E a) (ha : IsSquare a) :
    Module.finrank F (adjoin F {x}) = 1 := by
  obtain ⟨z,hz⟩ := ha.exists_sq
  rw [hz,map_pow] at hx
  rw [finrank_adjoin_simple_eq_one_iff,mem_bot]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h | h
  · exact ⟨z,h.symm⟩
  · exact ⟨-z,by rw [map_neg,h]⟩

theorem biquad_simple_bounds (hx : x ^ 2 = algebraMap F E a) :
    1 ≤ Module.finrank F (adjoin F {x}) ∧ Module.finrank F (adjoin F {x}) ≤ 2 := by
  by_cases ha : IsSquare a
  · rw [biquad_simple_one hx ha]
    decide
  · rw [biquad_simple_two hx ha]
    decide

theorem biquad_affine_basis (hx : x ^ 2 = algebraMap F E a) (ha : ¬ IsSquare a)
    (y : adjoin F {x}) :
    ∃ u v : F, y = algebraMap F (adjoin F {x}) u * AdjoinSimple.gen F x +
      algebraMap F (adjoin F {x}) v := by
  let B := adjoin.powerBasis (biquad_root_integral hx)
  obtain ⟨f,hf,he⟩ := B.exists_eq_aeval y
  change f.natDegree < (minpoly F x).natDegree at hf
  rw [biquad_root_minpoly hx ha,natDegree_X_pow_sub_C] at hf
  obtain ⟨u,v,h⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ hf)
  refine ⟨u,v,?_⟩
  simpa only [h,map_add,map_mul,aeval_X,aeval_C,B,adjoin.powerBasis_gen] using he

theorem biquad_affine_square [CharZero F] (hx : x ^ 2 = algebraMap F E a)
    (ha : ¬ IsSquare a) (u v : F)
    (he : algebraMap F E b = (algebraMap F E u * x + algebraMap F E v) ^ 2) :
    IsSquare b ∨ IsSquare (a*b) := by
  by_cases hu : u = 0
  · left
    refine (isSquare_iff_exists_sq b).mpr ⟨v,(algebraMap F E).injective ?_⟩
    simpa only [hu,map_zero,zero_mul,zero_add,map_pow] using he
  by_cases hv : v = 0
  · right
    refine (isSquare_iff_exists_sq _).mpr ⟨a*u,(algebraMap F E).injective ?_⟩
    rw [map_mul,he,hv,map_zero,add_zero,mul_pow,hx,map_pow,map_mul]
    ring
  have hn : algebraMap F E (2*u*v) ≠ 0 := by
    intro h
    exact mul_ne_zero (mul_ne_zero (two_ne_zero (α := F)) hu) hv
      ((algebraMap F E).injective (h.trans (map_zero _).symm))
  have hlin : algebraMap F E (b - (u^2*a + v^2)) = x * algebraMap F E (2*u*v) := by
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,he,← hx]
    ring
  let z := (b - (u^2*a + v^2)) / (2*u*v)
  have hz : algebraMap F E z = x := by
    dsimp [z]
    rw [map_div₀]
    exact (div_eq_iff hn).mpr hlin
  exfalso
  apply ha
  refine (isSquare_iff_exists_sq a).mpr ⟨z,(algebraMap F E).injective ?_⟩
  rw [map_pow,hz,hx]

theorem biquad_nonsquare_adjoin [CharZero F] (hx : x ^ 2 = algebraMap F E a)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a*b)) :
    ¬ IsSquare (algebraMap F (adjoin F {x}) b) := by
  intro hs
  obtain ⟨y,hy⟩ := hs.exists_sq
  obtain ⟨u,v,he⟩ := biquad_affine_basis hx ha y
  rw [he] at hy
  have hg : (AdjoinSimple.gen F x) ^ 2 = algebraMap F (adjoin F {x}) a := by
    apply Subtype.ext
    exact hx
  exact (biquad_affine_square hg ha u v hy).elim hb hab

end Manin
