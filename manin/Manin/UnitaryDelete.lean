import Manin.UnitaryTate

/-! Deletion of finitely many distinct Euler factors on the actual
integral ideals prime to q. This argument works for complex weights. -/

namespace Manin

open scoped Classical NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- Multiplication by P parametrizes exactly the ideals divisible by P.
The sum on this image picks up a single factor, including when the ideal
on the source side already has positive order at P. -/
private theorem multiple_sum {q : (Ideal (𝓞 K))⁰} (P : PrimeAway q)
    (g : PrimeToIdeal q → ℂ) {C L : ℂ} (hs : HasSum g L)
    (hm : ∀ I, g (narrowMul (primeToIdealOfPrime P) I) = C * g I) :
    HasSum (fun I : PrimeToIdeal q => if P.val ∣ I.val then g I else 0) (C * L) := by
  let m := narrowMul (primeToIdealOfPrime P)
  have hi : Function.Injective m := by
    intro I J h
    exact Subtype.ext (mul_left_cancel₀ P.property.1.ne_zero (congrArg Subtype.val h))
  refine (hi.hasSum_iff ?_).mp ?_
  · intro I h
    apply if_neg
    rintro ⟨J, hJ⟩
    have hj : J ≠ 0 := by
      rintro rfl
      exact I.property.1 (hJ.trans (mul_zero _))
    have hc : IsCoprime J q.val :=
      I.property.2.of_isCoprime_of_dvd_left (hJ.symm ▸ dvd_mul_left J P.val)
    exact h ⟨⟨J, hj, hc⟩, Subtype.ext hJ.symm⟩
  · refine (hs.mul_left C).congr_fun fun I => ?_
    rw [Function.comp_apply, if_pos (show P.val ∣ (m I).val from dvd_mul_right _ _)]
    exact hm I

/-- Remove exactly the primes in T. Only the multiplicative law and the
sum before deletion are required. -/
theorem unitary_delete {q : (Ideal (𝓞 K))⁰} (f : PrimeToIdeal q → ℂ)
    (hm : IdealMultiplicative f) {L : ℂ} (hs : HasSum f L) (T : Finset (PrimeAway q)) :
    HasSum (fun I : PrimeToIdeal q => if ∀ P ∈ T, ¬ P.val ∣ I.val then f I else 0)
      ((∏ P ∈ T, (1 - f (primeToIdealOfPrime P))) * L) := by
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | @insert P T hp ih =>
    let g : PrimeToIdeal q → ℂ := fun I => if ∀ Q ∈ T, ¬ Q.val ∣ I.val then f I else 0
    have hg (I : PrimeToIdeal q) :
        g (narrowMul (primeToIdealOfPrime P) I) = f (primeToIdealOfPrime P) * g I := by
      have he : (∀ Q ∈ T, ¬ Q.val ∣ (narrowMul (primeToIdealOfPrime P) I).val) ↔
          ∀ Q ∈ T, ¬ Q.val ∣ I.val := by
        refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd _), ?_⟩
        intro h Q hQ hd
        rcases Q.property.1.dvd_or_dvd hd with hdiv | hdiv
        · have heq : Q = P := Subtype.ext
            ((prime_dvd_prime_iff_eq Q.property.1 P.property.1).mp hdiv)
          exact hp (heq ▸ hQ)
        · exact h Q hQ hdiv
      unfold g
      rw [if_congr he (hm.2 _ _ _ rfl) rfl, mul_ite, mul_zero]
    have hsub := ih.sub (multiple_sum P g ih hg)
    rw [Finset.prod_insert hp, mul_assoc, sub_mul, one_mul]
    refine hsub.congr_fun fun I => ?_
    by_cases hd : P.val ∣ I.val <;> simp [g, hd]

end Manin
