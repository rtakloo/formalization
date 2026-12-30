import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.Finiteness

/-! §3, Lemma 3.3. In a number field extension E/K, count primes over a
finite place of K and compute their absolute norms by residue degrees. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The sum of ramification indices times inertia degrees bounds the number
of primes above v, including ramified primes. -/
theorem relativePrimes_encard_le_finrank (E : Type*) [Field E] [NumberField E] [Algebra K E]
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.asIdeal.primesOver (𝓞 E)).encard ≤ Module.finrank K E := by
  classical
  rw [← coe_primesOverFinset v.ne_bot (𝓞 E), Set.encard_coe_eq_coe_finsetCard, Nat.cast_le,
      ← Ideal.sum_ramification_inertia (𝓞 E) v.asIdeal K E v.ne_bot]
  calc
    _ = ∑ _ ∈ primesOverFinset v.asIdeal (𝓞 E), (1 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro P hP
      have hr := Ideal.Factors.ramificationIdx_ne_zero (S := 𝓞 E) v.asIdeal ⟨P,hP⟩
      have hl : P ∈ v.asIdeal.primesOver (𝓞 E) := by
        rw [← coe_primesOverFinset v.ne_bot (𝓞 E)]
        exact hP
      haveI : P.LiesOver v.asIdeal := hl.2
      exact Nat.mul_pos (Nat.pos_of_ne_zero hr) (Ideal.inertiaDeg_pos v.asIdeal P)

variable {E : Type*} [Field E] [NumberField E] [Algebra K E]
    {v : HeightOneSpectrum (𝓞 K)} {P : Ideal (𝓞 E)}

omit [NumberField K] [NumberField E] in
theorem relativePrime_ne_bot (hP : P ∈ v.asIdeal.primesOver (𝓞 E)) : P ≠ ⊥ := by
  haveI : P.LiesOver v.asIdeal := hP.2
  exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P

theorem relativePrime_inertiaDeg_pos (hP : P ∈ v.asIdeal.primesOver (𝓞 E)) :
    0 < v.asIdeal.inertiaDeg P := by
  haveI : P.LiesOver v.asIdeal := hP.2
  exact Ideal.inertiaDeg_pos v.asIdeal P

/-- The absolute norm is the cardinality of the residue field. -/
theorem relativePrime_absNorm (hP : P ∈ v.asIdeal.primesOver (𝓞 E)) :
    Ideal.absNorm P = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg P := by
  haveI : P.LiesOver v.asIdeal := hP.2
  letI := Ideal.Quotient.field v.asIdeal
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Ideal.inertiaDeg_algebraMap]
  exact Module.natCard_eq_pow_finrank

end Manin
