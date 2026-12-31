import Manin.NarrowRepresentatives
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Lemma 3.3. The usual prime-to-modulus condition for fractional ideals
gives numerator and denominator ideals supported away from the modulus. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- Separate the positive and negative parts of the prime exponents. -/
theorem narrowFraction_denominator {A : FractionalIdeal (𝓞 K)⁰ K} (hA : A ≠ 0)
    (h : ∀ v : (HeightOneSpectrum (𝓞 K)), v.asIdeal ∣ q.val → FractionalIdeal.count K v A = 0) :
    ∃ I J : PrimeToIdeal q, A = (I.val : FractionalIdeal (𝓞 K)⁰ K) / (J.val : FractionalIdeal (𝓞 K)⁰ K) := by
  let O : PrimeToIdeal q := ⟨1, one_ne_zero, isCoprime_one_left⟩
  have hO : (O.val : FractionalIdeal (𝓞 K)⁰ K) = 1 := FractionalIdeal.coeIdeal_eq_one.mpr rfl
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hA]
  apply finprod_induction (fun B : FractionalIdeal (𝓞 K)⁰ K => ∃ I J : PrimeToIdeal q,
    B = (I.val : FractionalIdeal (𝓞 K)⁰ K) / (J.val : FractionalIdeal (𝓞 K)⁰ K)) ⟨O, O, by rw [hO, div_one]⟩
  · rintro _ _ ⟨I, J, rfl⟩ ⟨L, M, rfl⟩
    refine ⟨narrowMul I L, narrowMul J M, ?_⟩
    simp only [narrowMul, FractionalIdeal.coeIdeal_mul, div_mul_div_comm]
  intro v
  by_cases hd : v.asIdeal ∣ q.val
  · exact ⟨O, O, by rw [h v hd, zpow_zero, hO, div_one]⟩
  have hc : IsCoprime v.asIdeal q.val := primeAway_coprime (q := q) ⟨v.asIdeal, v.prime, hd⟩
  let P (n : ℕ) : PrimeToIdeal q := ⟨v.asIdeal ^ n, pow_ne_zero n v.ne_bot, hc.pow_left⟩
  let e := FractionalIdeal.count K v A
  refine ⟨P e.toNat, P (-e).toNat, ?_⟩
  have hv : (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot
  simp only [P, FractionalIdeal.coeIdeal_pow]
  rw [← zpow_natCast_sub_natCast₀ hv]
  exact congrArg (fun n : ℤ => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n)
    (show e = (e.toNat : ℤ) - ((-e).toNat : ℤ) by omega)

/-- Every nonzero fractional ideal prime to the modulus admits an
integral representative in its narrow ray class. -/
theorem narrowFraction_integral {A : FractionalIdeal (𝓞 K)⁰ K} (hA : A ≠ 0)
    (h : ∀ v : (HeightOneSpectrum (𝓞 K)), v.asIdeal ∣ q.val → FractionalIdeal.count K v A = 0) :
    ∃ I : PrimeToIdeal q, ∃ x : Kˣ, NarrowLocal q x ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * I.val = A := by
  obtain ⟨I, J, rfl⟩ := narrowFraction_denominator hA h
  exact narrowFraction_representative I J

end Manin
