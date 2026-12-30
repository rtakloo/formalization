import Manin.PrimeRows
import Manin.PrimeModulus
import Manin.PrimeFibers

/-! §3. The row attached to one extension field, with primes grouped by
contraction and exponents given by inertia degrees. -/

namespace Manin
open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    {Q : (Ideal (𝓞 E))⁰}
    (hQ : ∀ P : Ideal (𝓞 E), Prime P →
      (¬ P ∣ Q.val ↔ ∃ n, P.under (𝓞 K) = (V n).asIdeal))
    {χ : PrimeToIdeal Q → ℂ} {ρ : ℂ}

noncomputable def placeNorm (V : ℕ → HeightOneSpectrum (𝓞 K)) (v : ℕ) : ℝ :=
  Ideal.absNorm (V v).asIdeal

theorem one_lt_placeNorm (V : ℕ → HeightOneSpectrum (𝓞 K)) (v : ℕ) : 1 < placeNorm V v :=
  lt_of_lt_of_le (by exact_mod_cast (rationalPrimeBelow_prime (V v)).one_lt)
    (rationalPrimeBelow_le_absNorm (V v))

noncomputable def arithmeticRow (χ : PrimeToIdeal Q → ℂ) : PrimeRow where
  primes v := ↥((V v).asIdeal.primesOver (𝓞 E))
  finite v := (Set.finite_of_encard_le_coe (relativePrimes_encard_le_finrank E (V v))).fintype
  degree v P := (V v).asIdeal.inertiaDeg P.val
  phase v P := χ (primeToIdealOfPrime (primeAwayOfOver hQ ⟨v,P⟩))

include hV in
theorem validRow_of_primeSupport (hn : ∀ I, ‖χ I‖ ≤ 1)
    (he : EulerCoordinate
      (fun P : PrimeAway Q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ)) ρ) :
    ValidRow (placeNorm V) (arithmeticRow hQ χ) ρ := by
  let e := primeIndexEquiv hV hQ
  have heq (P : PrimeAway Q) :
      placeNorm V (e P).1 ^ (arithmeticRow hQ χ).degree (e P).1 (e P).2 =
        idealNorm (primeToIdealOfPrime P) := by
    change (Ideal.absNorm (V (e P).1).asIdeal : ℝ) ^
      (V (e P).1).asIdeal.inertiaDeg (e P).2.val = (Ideal.absNorm P.val : ℝ)
    rw [← Nat.cast_pow,← relativePrime_absNorm (e P).2.property]
    exact congrArg (fun J : Ideal (𝓞 E) => (Ideal.absNorm J : ℝ))
      (primeIndexEquiv_val hV hQ P)
  refine ⟨⟨Module.finrank K E,fun v => ?_⟩,fun v P => relativePrime_inertiaDeg_pos P.property,
    fun _ _ => hn _,eulerCoordinate_reindex he e ?_ ?_⟩
  · rw [← Nat.cast_le (α := ENat),← ENat.card_eq_coe_fintype_card]
    exact relativePrimes_encard_le_finrank E (V v)
  · intro P
    exact congrArg Real.log (heq P)
  · intro P
    change χ (primeToIdealOfPrime (e.symm (e P))) /
      ((placeNorm V (e P).1 ^ (arithmeticRow hQ χ).degree (e P).1 (e P).2 : ℝ) : ℂ) = _
    rw [heq,e.symm_apply_apply]

include hV in
/-- The product of extended primes suffices when no larger conductor is needed. -/
theorem validRow_arithmetic {ψ : PrimeToIdeal (primeModulus E S) → ℂ}
    (hn : ∀ I, ‖ψ I‖ ≤ 1)
    (he : EulerCoordinate
      (fun P : PrimeAway (primeModulus E S) => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => ψ (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ)) ρ) :
    ValidRow (placeNorm V) (arithmeticRow (not_dvd_primeModulus_iff E hcov) ψ) ρ :=
  validRow_of_primeSupport hV (not_dvd_primeModulus_iff E hcov) hn he

end Manin
