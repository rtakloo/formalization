import Manin.BiquadBasis
import Mathlib.FieldTheory.Galois.Basic

/-! Example 9.3. Degree of the compositum of two quadratic radical
extensions in an arbitrary common overfield. -/

namespace Manin
open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {a b : F} {x y : E}

theorem biquad_degree_tower (F : Type*) [Field F] [Algebra F E] (x y : E) :
    Module.finrank F (adjoin F {x,y}) =
      Module.finrank F (adjoin F {x}) *
      Module.finrank (adjoin F {x}) (adjoin (adjoin F {x}) {y}) := by
  rw [← adjoin_simple_adjoin_simple]
  exact (Module.finrank_mul_finrank F (adjoin F {x}) (adjoin (adjoin F {x}) {y})).symm

theorem biquad_degree_four [CharZero F]
    (hx : x ^ 2 = algebraMap F E a) (hy : y ^ 2 = algebraMap F E b)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a*b)) :
    Module.finrank F (adjoin F {x,y}) = 4 := by
  have ht : y ^ 2 = algebraMap (adjoin F {x}) E (algebraMap F (adjoin F {x}) b) :=
    hy.trans (IsScalarTower.algebraMap_apply F (adjoin F {x}) E b)
  rw [biquad_degree_tower,biquad_simple_two hx ha,
    biquad_simple_two ht (biquad_nonsquare_adjoin hx ha hb hab)]

theorem biquad_square_adjoin_of_product (hx : x ^ 2 = algebraMap F E a)
    (ha : a ≠ 0) (hab : IsSquare (a*b)) :
    IsSquare (algebraMap F (adjoin F {x}) b) := by
  obtain ⟨z,hz⟩ := hab.exists_sq
  have hg : (AdjoinSimple.gen F x) ^ 2 = algebraMap F (adjoin F {x}) a := by
    apply Subtype.ext
    exact hx
  have hn : algebraMap F (adjoin F {x}) a ≠ 0 := by
    intro h
    exact ha ((algebraMap F (adjoin F {x})).injective (h.trans (map_zero _).symm))
  refine (isSquare_iff_exists_sq _).mpr
    ⟨algebraMap F (adjoin F {x}) z / AdjoinSimple.gen F x,?_⟩
  rw [div_pow,hg,← map_pow,← hz,map_mul,eq_div_iff hn,mul_comm]

theorem biquad_degree_le_two
    (hx : x ^ 2 = algebraMap F E a) (hy : y ^ 2 = algebraMap F E b)
    (h : IsSquare a ∨ IsSquare b ∨ IsSquare (a*b)) :
    Module.finrank F (adjoin F {x,y}) ≤ 2 := by
  have ht : y ^ 2 = algebraMap (adjoin F {x}) E (algebraMap F (adjoin F {x}) b) :=
    hy.trans (IsScalarTower.algebraMap_apply F (adjoin F {x}) E b)
  rw [biquad_degree_tower]
  by_cases ha : IsSquare a
  · rw [biquad_simple_one hx ha,one_mul]
    exact (biquad_simple_bounds ht).2
  have hs : IsSquare (algebraMap F (adjoin F {x}) b) := by
    rcases h.resolve_left ha with hb | hab
    · exact hb.map (algebraMap F (adjoin F {x}))
    · exact biquad_square_adjoin_of_product hx (fun he => ha (he.symm ▸ IsSquare.zero)) hab
  rw [biquad_simple_one ht hs,mul_one]
  exact (biquad_simple_bounds hx).2

theorem biquad_degree_positive
    (hx : x ^ 2 = algebraMap F E a) (hy : y ^ 2 = algebraMap F E b) :
    0 < Module.finrank F (adjoin F {x,y}) := by
  have ht : y ^ 2 = algebraMap (adjoin F {x}) E (algebraMap F (adjoin F {x}) b) :=
    hy.trans (IsScalarTower.algebraMap_apply F (adjoin F {x}) E b)
  rw [biquad_degree_tower]
  exact Nat.mul_pos (biquad_simple_bounds hx).1 (biquad_simple_bounds ht).1

theorem biquad_simple_normal (hx : x ^ 2 = algebraMap F E a) :
    Normal F (adjoin F {x}) := by
  by_cases ha : IsSquare a
  · have h : adjoin F {x} = ⊥ := IntermediateField.finrank_eq_one_iff.mp
      (biquad_simple_one hx ha)
    rw [h]
    infer_instance
  · letI : Algebra.IsQuadraticExtension F (adjoin F {x}) :=
      { finrank_eq_two' := biquad_simple_two hx ha }
    infer_instance

theorem biquad_galois [CharZero F]
    (hx : x ^ 2 = algebraMap F E a) (hy : y ^ 2 = algebraMap F E b) :
    IsGalois F (adjoin F {x,y}) := by
  letI : FiniteDimensional F (adjoin F {x,y}) :=
    Module.finite_of_finrank_pos (biquad_degree_positive hx hy)
  refine isGalois_iff.mpr ⟨inferInstance,?_⟩
  letI := biquad_simple_normal hx
  letI := biquad_simple_normal hy
  rw [← Set.singleton_union,adjoin_union]
  infer_instance

theorem biquad_aut_card [CharZero F]
    (hx : x ^ 2 = algebraMap F E a) (hy : y ^ 2 = algebraMap F E b) :
    Nat.card (adjoin F {x,y} ≃ₐ[F] adjoin F {x,y}) =
      Module.finrank F (adjoin F {x,y}) := by
  letI : FiniteDimensional F (adjoin F {x,y}) :=
    Module.finite_of_finrank_pos (biquad_degree_positive hx hy)
  letI := biquad_galois hx hy
  rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

end Manin
