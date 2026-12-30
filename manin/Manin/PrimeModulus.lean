import Manin.PrimeIndex
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Ideal.GoingUp

/-! §3, Lemma 3.3. The product of the extended exceptional ideals
excludes precisely the primes lying over the omitted base places. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (E : Type*) [Field E] [NumberField E]
    [Algebra K E] {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}

/-- A nonzero ideal supported on the exceptional places of the extension. -/
noncomputable def primeModulus (S : Finset (HeightOneSpectrum (𝓞 K))) : (Ideal (𝓞 E))⁰ :=
  ⟨∏ v ∈ S, v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)), mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun v _ => Ideal.map_ne_bot_of_ne_bot v.ne_bot)⟩

omit [NumberField K] [NumberField E] in
theorem primeModulus_ne_bot (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (primeModulus E S).val ≠ ⊥ :=
  nonZeroDivisors.coe_ne_zero (primeModulus E S)

/-- Divisibility by a prime is detected by its contraction to the base. -/
theorem dvd_primeModulus_iff (S : Finset (HeightOneSpectrum (𝓞 K)))
    (P : Ideal (𝓞 E)) (hP : Prime P) :
    P ∣ (primeModulus E S).val ↔ ∃ v ∈ S, P.under (𝓞 K) = v.asIdeal := by
  change P ∣ (∏ v ∈ S, v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E))) ↔ _
  rw [hP.dvd_finset_prod_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  constructor
  · intro h
    exact (v.isMaximal.eq_of_le (Ideal.comap_ne_top _ (Ideal.isPrime_of_prime hP).ne_top) h).symm
  · intro h
    exact h.ge

/-- The complement condition on the listing is enough for the omitted
prime condition. No injectivity is needed here. -/
theorem not_dvd_primeModulus_iff (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (P : Ideal (𝓞 E)) (hP : Prime P) :
    ¬ P ∣ (primeModulus E S).val ↔ ∃ n, P.under (𝓞 K) = (V n).asIdeal := by
  have hu : P.under (𝓞 K) ≠ ⊥ := fun h => hP.ne_zero (Ideal.eq_bot_of_comap_eq_bot h)
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P.under (𝓞 K), (Ideal.isPrime_of_prime hP).comap _, hu⟩
  rw [dvd_primeModulus_iff E S P hP]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (hcov w).mp (fun hw => h ⟨w, hw, rfl⟩)
    exact ⟨n, congrArg HeightOneSpectrum.asIdeal hn.symm⟩
  · rintro ⟨n, hn⟩ ⟨v, hv, he⟩
    exact (hcov v).mpr ⟨n, HeightOneSpectrum.ext (hn.symm.trans he)⟩ hv

/-- Prime indexing for the modulus constructed from S. -/
noncomputable def primeModulusIndexEquiv (hV : Function.Injective V)
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v) :
    PrimeAway (primeModulus E S) ≃ (Σ n : ℕ, ↥((V n).asIdeal.primesOver (𝓞 E))) :=
  primeIndexEquiv hV (not_dvd_primeModulus_iff E hcov)

end Manin
