import Manin.NormWindows
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Ideal

/-! §3. Unique factorization of integral ideals coprime to a modulus
as finitely supported exponent vectors at the remaining primes. -/

namespace Manin

open scoped NumberField nonZeroDivisors
open UniqueFactorizationMonoid

variable {K : Type*} [Field K] [NumberField K]

/-- Prime elements of the ideal monoid are the nonzero prime ideals. -/
abbrev PrimeAway (q : (Ideal (𝓞 K))⁰) :=
  {P : Ideal (𝓞 K) // Prime P ∧ ¬ P ∣ q.val}

variable {q : (Ideal (𝓞 K))⁰}

theorem primeAway_coprime (P : PrimeAway q) : IsCoprime P.val q.val := by
  have hr := P.property.1.irreducible.isRelPrime_iff_not_dvd.mpr P.property.2
  exact Ideal.isCoprime_iff_gcd.mpr (isUnit_iff_eq_one.mp
    (hr (gcd_dvd_left _ _) (gcd_dvd_right _ _)))

/-- Multiply the prescribed prime powers. -/
noncomputable def idealOfExponents (f : PrimeAway q →₀ ℕ) : PrimeToIdeal q :=
  ⟨f.prod (fun P n => P.val ^ n),
    Finset.prod_ne_zero_iff.mpr (fun P _ => pow_ne_zero _ P.property.1.ne_zero),
    IsCoprime.prod_left (fun P _ => (primeAway_coprime P).pow_left)⟩

theorem normalizedFactors_idealOfExponents (f : PrimeAway q →₀ ℕ) :
    normalizedFactors (idealOfExponents f).val = f.toMultiset.map Subtype.val := by
  classical
  have he : (idealOfExponents f).val = (f.toMultiset.map Subtype.val).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp only [Finsupp.count_toMultiset]
    rfl
  rw [he]
  apply normalizedFactors_prod_of_prime
  intro P hP
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hP
  exact p.property.1

theorem bijective_idealOfExponents (q : (Ideal (𝓞 K))⁰) :
    Function.Bijective (idealOfExponents (q := q)) := by
  classical
  constructor
  · intro f g h
    have he := congrArg (fun I : PrimeToIdeal q => normalizedFactors I.val) h
    simp only [normalizedFactors_idealOfExponents] at he
    have hfg := Multiset.map_injective Subtype.val_injective he
    simpa only [Finsupp.toMultiset_toFinsupp] using congrArg Multiset.toFinsupp hfg
  · intro I
    let lift : {P // P ∈ normalizedFactors I.val} → PrimeAway q := fun P =>
      ⟨P.val, prime_of_normalized_factor _ P.property, fun hd =>
        (prime_of_normalized_factor _ P.property).not_unit
          (I.property.2.isUnit_of_dvd' (dvd_of_mem_normalizedFactors P.property) hd)⟩
    refine ⟨((normalizedFactors I.val).attach.map lift).toFinsupp, ?_⟩
    apply Subtype.ext
    apply associated_iff_eq.mp
    apply (associated_iff_normalizedFactors_eq_normalizedFactors
      (idealOfExponents _).property.1 I.property.1).mpr
    rw [normalizedFactors_idealOfExponents, Multiset.toFinsupp_toMultiset, Multiset.map_map]
    exact Multiset.attach_map_val _

/-- Unique prime exponents for the nonzero integral ideals prime to q. -/
noncomputable def idealExponentEquiv (q : (Ideal (𝓞 K))⁰) :
    PrimeToIdeal q ≃ (PrimeAway q →₀ ℕ) :=
  (Equiv.ofBijective _ (bijective_idealOfExponents q)).symm

theorem prod_idealExponentEquiv (I : PrimeToIdeal q) :
    (idealExponentEquiv q I).prod (fun P n => P.val ^ n) = I.val :=
  congrArg Subtype.val ((idealExponentEquiv q).symm_apply_apply I)

end Manin
