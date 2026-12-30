import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.Real.Archimedean

/-! Lemma 3.3, Step 1. Norm windows for the nonzero integral ideals
coprime to a fixed nonzero modulus in a number field. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- Nonzero integral ideals omitting the primes dividing the modulus q. -/
abbrev PrimeToIdeal (q : (Ideal (𝓞 K))⁰) :=
  {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I q.val}

/-- The absolute norm as a real weight. -/
noncomputable def idealNorm {q : (Ideal (𝓞 K))⁰} (I : PrimeToIdeal q) : ℝ :=
  Ideal.absNorm I.val

theorem one_le_idealNorm {q : (Ideal (𝓞 K))⁰} (I : PrimeToIdeal q) : 1 ≤ idealNorm I := by
  have hp : 0 < Ideal.absNorm I.val :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.property.1)
  unfold idealNorm
  exact_mod_cast hp

/-- A real cutoff gives a finite subset even when the cutoff is negative. -/
theorem finite_idealNorm_le (q : (Ideal (𝓞 K))⁰) (X : ℝ) :
    {I : PrimeToIdeal q | idealNorm I ≤ X}.Finite := by
  have h := Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌊X⌋₊
  let f : PrimeToIdeal q → Ideal (𝓞 K) := Subtype.val
  have hi : Function.Injective f := Subtype.val_injective
  exact (h.preimage hi.injOn).subset fun I hI => Nat.le_floor hI

/-- The finite norm window used in the ideal sums. -/
noncomputable def normWindow (q : (Ideal (𝓞 K))⁰) (X : ℝ) : Finset (PrimeToIdeal q) :=
  (finite_idealNorm_le q X).toFinset

theorem mem_normWindow (q : (Ideal (𝓞 K))⁰) (X : ℝ) (I : PrimeToIdeal q) :
    I ∈ normWindow q X ↔ idealNorm I ≤ X :=
  Set.Finite.mem_toFinset _

end Manin
