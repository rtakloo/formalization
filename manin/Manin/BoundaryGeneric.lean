import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Ideal.Height

/-! §6. In an integral scheme, a point of codimension one has only
the generic point as a strict generalization. This rules out any strict
generalization in the complement of a nonempty open. -/

namespace Manin

open AlgebraicGeometry TopologicalSpace

variable {X : Scheme} [IsIntegral X] {x y : X}

theorem generic_or_eq_of_specializes_dim_one (hd : ringKrullDim (X.presheaf.stalk x) = 1)
    (hyx : y ⤳ x) : y = genericPoint X ∨ y = x := by
  let U := (X.affineCover.map x).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  let a : U := ⟨x, X.affineCover.covers x⟩
  let b : U := ⟨y, hyx.mem_open U.isOpen a.2⟩
  haveI : Nonempty U := ⟨a⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf a
  haveI := hU.isLocalization_stalk a
  have hh : Order.height (hU.primeIdealOf a) = 1 := by
    have he := IsLocalization.AtPrime.ringKrullDim_eq_height
      (hU.primeIdealOf a).asIdeal (X.presheaf.stalk a)
    rw [Ideal.height_eq_primeHeight] at he
    exact WithBot.coe_inj.mp (he.symm.trans hd)
  have hs : b ⤳ a := (subtype_specializes_iff b a).mpr hyx
  have hle : hU.primeIdealOf b ≤ hU.primeIdealOf a :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr (hs.map hU.isoSpec.hom.base.hom.2)
  have hinj : Function.Injective hU.primeIdealOf := by
    intro i j h
    apply Subtype.ext
    exact (hU.fromSpec_primeIdealOf i).symm.trans
      ((congrArg hU.fromSpec.base h).trans (hU.fromSpec_primeIdealOf j))
  rcases hle.eq_or_lt with he | hlt
  · exact Or.inr (congrArg Subtype.val (hinj he))
  left
  have hzero : Order.height (hU.primeIdealOf b) = 0 := by
    have ht := (Order.height_le_coe_iff (n := 1)).mp
      (show Order.height (hU.primeIdealOf a) ≤ ↑(1 : ℕ) by simp [hh]) _ hlt
    exact ENat.lt_one_iff_eq_zero.mp (by simpa only [Nat.cast_one] using ht)
  have hbot : hU.primeIdealOf b = ⊥ :=
    le_antisymm (Order.height_eq_zero.mp hzero bot_le) bot_le
  rw [← genericPoint_eq_bot_of_affine, ← hU.primeIdealOf_genericPoint] at hbot
  exact congrArg Subtype.val (hinj hbot)

theorem boundary_eq_of_specializes_dim_one {V : X.Opens} [hV : Nonempty V]
    (hd : ringKrullDim (X.presheaf.stalk x) = 1) (hy : y ∉ V) (hyx : y ⤳ x) :
    y = x := by
  apply (generic_or_eq_of_specializes_dim_one hd hyx).resolve_left
  intro he
  apply hy
  rw [he]
  exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hV)

end Manin
