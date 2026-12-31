import Manin.EulerReciprocals
import Manin.IdealDivergence
import Manin.PrimeFibers

/-! §6. Divergence of the ideal series forces divergence of the
prime ideal series by a finite geometric expansion. -/
namespace Manin
open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {E : Type*} [Field E] [NumberField E] {q : (Ideal (𝓞 E))⁰}

theorem inv_idealNorm_eq_prod (I : PrimeToIdeal q) :
    (idealNorm I)⁻¹ = (idealExponentEquiv q I).prod
      (fun P n => (idealNorm (primeToIdealOfPrime P))⁻¹ ^ n) := by
  rw [idealMultiplicative_eq_prod idealNorm_multiplicative I]
  simp only [Finsupp.prod, inv_pow, Finset.prod_inv_distrib]

theorem summable_away_primes
    (hs : Summable (fun P : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm P.asIdeal : ℝ)⁻¹))
    (q : (Ideal (𝓞 E))⁰) :
    Summable (fun P : PrimeAway q => (idealNorm (primeToIdealOfPrime P))⁻¹) := by
  let v : PrimeAway q → HeightOneSpectrum (𝓞 E) :=
    fun P => ⟨P.val,Ideal.isPrime_of_prime P.property.1,P.property.1.ne_zero⟩
  have hv : Function.Injective v := fun _ _ h => Subtype.ext (congrArg (·.asIdeal) h)
  refine (hs.comp_injective hv).congr ?_
  intro P
  rfl

theorem away_reciprocal_half (P : PrimeAway q) :
    (idealNorm (primeToIdealOfPrime P))⁻¹ ≤ 1/2 := by
  have hp : Ideal.absNorm P.val ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp P.property.1.ne_zero
  have h1 : Ideal.absNorm P.val ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp
    (Ideal.isPrime_of_prime P.property.1).ne_top
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.val : ℝ) := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm P.val by omega)
  change (Ideal.absNorm P.val : ℝ)⁻¹ ≤ _
  simpa only [one_div] using one_div_le_one_div_of_le zero_lt_two h2

theorem summable_reindexed_products {ι κ : Type*} (e : κ ≃ (ι →₀ ℕ)) (a : ι → ℝ)
    (b : κ → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1/2) (hs : Summable a)
    (hb : ∀ i, b i = (e i).prod (fun j n => a j ^ n)) : Summable b := by
  have ht := summable_exponent_products h0 h1 hs
  exact (ht.comp_injective e.injective).congr fun i => (hb i).symm

theorem summable_ideals_of_primes
    (hs : Summable (fun P : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm P.asIdeal : ℝ)⁻¹))
    (q : (Ideal (𝓞 E))⁰) :
    Summable (fun I : PrimeToIdeal q => (idealNorm I)⁻¹) :=
  summable_reindexed_products (idealExponentEquiv q)
    (fun P => (idealNorm (primeToIdealOfPrime P))⁻¹) (fun I => (idealNorm I)⁻¹)
    (fun P => inv_nonneg.mpr (zero_le_one.trans (one_le_idealNorm (primeToIdealOfPrime P))))
    away_reciprocal_half (summable_away_primes hs q) inv_idealNorm_eq_prod

theorem prime_reciprocals_of_ideal_divergence
    (h : ¬ Summable (fun I : PrimeToIdeal q => (idealNorm I)⁻¹)) :
    ¬ Summable (fun P : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm P.asIdeal : ℝ)⁻¹) :=
  fun hs => h (summable_ideals_of_primes hs q)

theorem prime_reciprocals_of_field_count {α : ℝ}
    (h : FieldCountInput q α) (hp : 0 < rayResidue q α) :
    ¬ Summable (fun P : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm P.asIdeal : ℝ)⁻¹) :=
  prime_reciprocals_of_ideal_divergence (ideal_reciprocals_diverge h hp)

end Manin
