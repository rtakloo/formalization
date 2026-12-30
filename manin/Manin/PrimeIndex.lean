import Manin.IdealFactors
import Manin.RelativePrimes

/-! §3, Lemma 3.3. Group primes away from a modulus by the unique
listed prime of the base field below each of them. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra K E]
    {Q : (Ideal (𝓞 E))⁰} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V)
    (hQ : ∀ P : Ideal (𝓞 E), Prime P →
      (¬ P ∣ Q.val ↔ ∃ n, P.under (𝓞 K) = (V n).asIdeal))

/-- Forget the base place, retaining the ideal with its coprimality condition. -/
noncomputable def primeAwayOfOver
    (x : Σ n : ℕ, ↥((V n).asIdeal.primesOver (𝓞 E))) : PrimeAway Q :=
  let hp := Ideal.prime_of_isPrime (relativePrime_ne_bot x.2.property) x.2.property.1
  ⟨x.2.val, hp, (hQ _ hp).mpr ⟨x.1, x.2.property.2.over.symm⟩⟩

include hV in
theorem bijective_primeAwayOfOver : Function.Bijective (primeAwayOfOver hQ) := by
  constructor
  · rintro ⟨i, P⟩ ⟨j, R⟩ he
    have hPR : P.val = R.val := congrArg Subtype.val he
    have hij : i = j := hV (HeightOneSpectrum.ext (P.property.2.over.trans
      ((congrArg (Ideal.under (𝓞 K)) hPR).trans R.property.2.over.symm)))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hPR)
  · intro P
    obtain ⟨n, hn⟩ := (hQ _ P.property.1).mp P.property.2
    exact ⟨⟨n, P.val, Ideal.isPrime_of_prime P.property.1, ⟨hn.symm⟩⟩, Subtype.ext rfl⟩

/-- The arithmetic indexing of local Euler factors by base places. -/
noncomputable def primeIndexEquiv :
    PrimeAway Q ≃ (Σ n : ℕ, ↥((V n).asIdeal.primesOver (𝓞 E))) :=
  (Equiv.ofBijective _ (bijective_primeAwayOfOver hV hQ)).symm

theorem primeIndexEquiv_symm_val (x : Σ n : ℕ, ↥((V n).asIdeal.primesOver (𝓞 E))) :
    ((primeIndexEquiv hV hQ).symm x).val = x.2.val := rfl

theorem primeIndexEquiv_val (P : PrimeAway Q) :
    (primeIndexEquiv hV hQ P).2.val = P.val :=
  congrArg Subtype.val ((primeIndexEquiv hV hQ).symm_apply_apply P)

theorem primeIndexEquiv_under (P : PrimeAway Q) :
    P.val.under (𝓞 K) = (V (primeIndexEquiv hV hQ P).1).asIdeal := by
  exact (congrArg (Ideal.under (𝓞 K)) (primeIndexEquiv_val hV hQ P).symm).trans
    (primeIndexEquiv hV hQ P).2.property.2.over.symm

theorem primeIndexEquiv_mem (P : PrimeAway Q) :
    P.val ∈ (V (primeIndexEquiv hV hQ P).1).asIdeal.primesOver (𝓞 E) :=
  ⟨Ideal.isPrime_of_prime P.property.1, ⟨(primeIndexEquiv_under hV hQ P).symm⟩⟩

variable [NumberField K]

theorem primeIndexEquiv_absNorm (P : PrimeAway Q) :
    Ideal.absNorm P.val = Ideal.absNorm (V (primeIndexEquiv hV hQ P).1).asIdeal ^
      (V (primeIndexEquiv hV hQ P).1).asIdeal.inertiaDeg P.val :=
  relativePrime_absNorm (primeIndexEquiv_mem hV hQ P)

theorem primeIndexEquiv_inertiaDeg_pos (P : PrimeAway Q) :
    0 < (V (primeIndexEquiv hV hQ P).1).asIdeal.inertiaDeg P.val :=
  relativePrime_inertiaDeg_pos (primeIndexEquiv_mem hV hQ P)

end Manin
