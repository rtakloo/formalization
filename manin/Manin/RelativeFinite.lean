import Mathlib.FieldTheory.Differential.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-! Lemma 9.1, Step 3. A derivation detecting a transcendence coordinate
extends to a finite algebraic extension of its rational function field
in characteristic zero. -/

namespace Manin

variable {K E : Type*} [Field K] [Field E] [CharZero E] [Algebra K E]
  (F : Type*) [Field F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
  [FiniteDimensional E F]

/-- Extend a relative derivation through a finite extension. The absolute
derivation obtained from the primitive element still kills the base field. -/
theorem relative_finite_derivation (d : Derivation K E E) :
    ∃ δ : Derivation K F F, ∀ y : E, δ (algebraMap E F y) = algebraMap E F (d y) := by
  have hExt : ∃ D : Derivation ℤ F F,
      ∀ y : E, D (algebraMap E F y) = algebraMap E F (d y) := by
    letI : Differential E := ⟨d.restrictScalars ℤ⟩
    letI : Differential F := Differential.differentialFiniteDimensional E F
    letI : DifferentialAlgebra E F :=
      Differential.differentialAlgebraFiniteDimensional (F := E) (K := F)
    exact ⟨Differential.deriv, fun y => deriv_algebraMap (B := F) y⟩
  obtain ⟨D, hD⟩ := hExt
  have hc (a : K) : D (algebraMap K F a) = 0 := by
    rw [IsScalarTower.algebraMap_apply K E F, hD, d.map_algebraMap, map_zero]
  let δ : Derivation K F F :=
    { toFun := fun x => D x
      map_add' := fun x y => map_add D x y
      map_smul' := by
        intro a x
        change D (a • x) = a • D x
        rw [Algebra.smul_def a x, D.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def a (D x)]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  exact ⟨δ, hD⟩

/-- A nonzero derivative on the smaller field detects a nonzero Kähler
differential on the larger field. -/
theorem relative_finite_differential (d : Derivation K E E) {x : E} (hx : d x ≠ 0) :
    KaehlerDifferential.D K F (algebraMap E F x) ≠ 0 := by
  obtain ⟨δ, hδ⟩ := relative_finite_derivation F d
  intro he
  apply hx
  apply (algebraMap E F).injective
  rw [map_zero, ← hδ, ← δ.liftKaehlerDifferential_comp_D, he, map_zero]

end Manin
