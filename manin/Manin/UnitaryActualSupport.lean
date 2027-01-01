import Manin.UnitaryCommon
import Manin.ExceptionalPrimes

/-! §3, Lemma 3.3, Step 1 (v1 lines 1453–1458, 1500–1509).
For the manuscript application, `ι` is its active label set `I′`, `K i`
is the chosen field `Fᵢ`, and `S` is the finite set of omitted places of
the base field `F`. Inactive labels contribute the separate factor `δ₀`.
The auxiliary modulus `q i` includes every prime above each place in `S`
with a positive exponent; exponent one is a permitted choice. The paper
does not specify these exponents. Identifying the geometric labels and
chosen components with these arithmetic data remains an application input. -/

namespace Manin

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]
    {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Algebra F (K i)]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {q : ∀ i, (Ideal (𝓞 (K i)))⁰} {e : ∀ i, Ideal (𝓞 (K i)) → ℕ}

/-- The finite primes above the specified finite part of the omitted set. -/
noncomputable def unitaryActualPrimes (E : Type) [Field E] [NumberField E] [Algebra F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Finset (Ideal (𝓞 E)) :=
  S.biUnion fun v ↦ primesOverFinset v.asIdeal (𝓞 E)

private theorem actual_mem {E : Type} [Field E] [NumberField E] [Algebra F E]
    {P : Ideal (𝓞 E)} :
    P ∈ unitaryActualPrimes E S ↔ Prime P ∧ P ∣ (primeModulus E S).val := by
  rw [unitaryActualPrimes, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hP⟩
    have ho : P ∈ v.asIdeal.primesOver (𝓞 E) := by
      rw [← coe_primesOverFinset v.ne_bot (𝓞 E)]
      exact hP
    have hp := Ideal.prime_of_isPrime (relativePrime_ne_bot ho) ho.1
    exact ⟨hp, (dvd_primeModulus_iff E S P hp).mpr ⟨v, hv, ho.2.over.symm⟩⟩
  · rintro ⟨hp, hd⟩
    obtain ⟨v, hv, he⟩ := (dvd_primeModulus_iff E S P hp).mp hd
    refine ⟨v, hv, ?_⟩
    rw [← Finset.mem_coe, coe_primesOverFinset v.ne_bot (𝓞 E)]
    exact ⟨Ideal.isPrime_of_prime hp, ⟨he.symm⟩⟩

variable (hq : ∀ i, (q i).val = ∏ P ∈ unitaryActualPrimes (K i) S, P ^ e i P)
    (he : ∀ i, ∀ P ∈ unitaryActualPrimes (K i) S, 0 < e i P)

include hq he

/-- Positive exponents preserve precisely the primes over the omitted places. -/
theorem unitary_actual_support (i : ι) (v : HeightOneSpectrum (𝓞 (K i))) :
    v.asIdeal ∣ (q i).val ↔ unitaryBelow F v ∈ S := by
  rw [hq i, v.prime.dvd_finset_prod_iff, ← unitaryBelow_dvd F v S]
  constructor
  · rintro ⟨P, hP, hd⟩
    have hp := actual_mem.mp hP
    rw [(prime_dvd_prime_iff_eq v.prime hp.1).mp (v.prime.dvd_of_dvd_pow hd)]
    exact hp.2
  · intro hd
    have hv := actual_mem.mpr ⟨v.prime, hd⟩
    exact ⟨v.asIdeal, hv, dvd_pow_self _ (he i _ hv).ne'⟩

/-- The ideal condition in the sum for each label, including nonvanishing. -/
theorem unitary_actual_primeToIdeal (i : ι) (A : Ideal (𝓞 (K i))) :
    (A ≠ ⊥ ∧ IsCoprime A (q i).val) ↔ A ≠ ⊥ ∧
      ∀ v : HeightOneSpectrum (𝓞 (K i)), unitaryBelow F v ∈ S → ¬ v.asIdeal ∣ A := by
  refine and_congr_right fun ha ↦ ⟨fun hc v hv hd ↦
    v.prime.not_unit (hc.isUnit_of_dvd' hd ((unitary_actual_support hq he i v).mpr hv)), ?_⟩
  intro h
  have hr : IsRelPrime A (q i).val := by
    apply (isRelPrime_iff_no_prime_factors ha).mpr
    intro P hA hQ hp
    let v : HeightOneSpectrum (𝓞 (K i)) := ⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    exact h v ((unitary_actual_support hq he i v).mp hQ) hA
  exact Ideal.isCoprime_iff_gcd.mpr (isUnit_iff_eq_one.mp
    (hr (gcd_dvd_left _ _) (gcd_dvd_right _ _)))

/-- Reindex the ideal sum by the canonical modulus, preserving each underlying ideal. -/
noncomputable def unitaryActualEquiv (i : ι) :
    PrimeToIdeal (q i) ≃ PrimeToIdeal (primeModulus (K i) S) := by
  have hs (P : Ideal (𝓞 (K i))) (hp : Prime P) :
      P ∣ (q i).val ↔ P ∣ (primeModulus (K i) S).val := by
    let v : HeightOneSpectrum (𝓞 (K i)) := ⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    exact (unitary_actual_support hq he i v).trans (unitaryBelow_dvd F v S).symm
  have h₁ : UnitaryNested (primeModulus (K i) S) (q i) := fun P hp ↦ (hs P hp).mpr
  have h₂ : UnitaryNested (q i) (primeModulus (K i) S) := fun P hp ↦ (hs P hp).mp
  exact
    { toFun := unitaryRestrict h₁
      invFun := unitaryRestrict h₂
      left_inv := fun A ↦ Subtype.ext
        ((unitaryRestrict_val h₂ _).trans (unitaryRestrict_val h₁ A))
      right_inv := fun A ↦ Subtype.ext
        ((unitaryRestrict_val h₁ _).trans (unitaryRestrict_val h₂ A)) }

end Manin
