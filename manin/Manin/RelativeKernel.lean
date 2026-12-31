import Manin.RelativeFinite
import Manin.RelativePartial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Lemma 9.1. In characteristic zero the kernel of the universal
derivation on a finitely generated field consists of algebraic elements.
Extend a transcendental singleton to a basis, then extend the corresponding
partial derivative along a finite field extension. -/

namespace Manin
open IntermediateField

universe u
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem relative_finite_over_basis (hfg : (⊤ : IntermediateField K F).FG)
    {ι : Type u} {t : ι → F} (ht : IsTranscendenceBasis K t) :
    FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F := by
  obtain ⟨s,hs,hgen⟩ := IntermediateField.fg_def.mp hfg
  let E := IntermediateField.adjoin K (Set.range t)
  letI : Finite s := hs.to_subtype
  letI : Algebra.IsAlgebraic E F := ht.isAlgebraic_field
  have hfin : FiniteDimensional E (IntermediateField.adjoin E s) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral
  have he : IntermediateField.adjoin E s = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hgen
  rw [he] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem relative_field_kernel [CharZero F] (hfg : (⊤ : IntermediateField K F).FG)
    (x : F) (hzero : KaehlerDifferential.D K F x = 0) : IsAlgebraic K x := by
  by_contra ht
  have hind : AlgebraicIndepOn K id ({x} : Set F) :=
    (algebraicIndependent_singleton_iff (x := fun y : ({x} : Set F) => id y.val)
      (R := K) ⟨x,rfl⟩).mpr ht
  obtain ⟨s,hs,hbasis⟩ := exists_isTranscendenceBasis_superset hind
  let t : s → F := Subtype.val
  let E := IntermediateField.adjoin K (Set.range t)
  let i : s := ⟨x,hs rfl⟩
  letI : FiniteDimensional E F := relative_finite_over_basis hfg hbasis
  obtain ⟨δ,hδ⟩ := relative_partial hbasis.1 i
  exact relative_finite_differential F δ (hδ.trans_ne one_ne_zero) hzero

end Manin
