import Manin.ExceptionalPrimes

/-! §3, Lemma 3.3. Multiplying the exceptional modulus by a conductor
supported above the omitted places preserves the Euler factors and residue. -/

namespace Manin

open IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

variable {E : Type*} [Field E] [NumberField E]

/-- Only the prime support of the modulus enters the residue. -/
theorem rayResidue_eq_of_same_prime_divisors {C D : (Ideal (𝓞 E))⁰}
    (h : ∀ P : Ideal (𝓞 E), Prime P → (P ∣ C.val ↔ P ∣ D.val)) (α : ℝ) :
    rayResidue C α = rayResidue D α := by
  classical
  have hd (P : Ideal (𝓞 E)) :
      P ∈ (factors C.val).toFinset ↔ Prime P ∧ P ∣ D.val :=
    (mem_ideal_prime_factors C P).trans (and_congr_right (h P))
  rw [rayResidue_eq_product α (mem_ideal_prime_factors C), rayResidue_eq_product α hd]

variable {K : Type*} [Field K] [NumberField K] [Algebra K E]
    {C : (Ideal (𝓞 E))⁰} {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hC : ∀ P : Ideal (𝓞 E), Prime P → P ∣ C.val →
      ∃ v ∈ S, P.under (𝓞 K) = v.asIdeal)

include hC

/-- Extra conductor powers contribute no new prime divisors. -/
theorem dvd_largerModulus_iff (P : Ideal (𝓞 E)) (hP : Prime P) :
    P ∣ (C * primeModulus E S).val ↔ P ∣ (primeModulus E S).val := by
  change P ∣ C.val * (primeModulus E S).val ↔ _
  rw [hP.dvd_mul]
  exact ⟨fun hdiv => hdiv.elim (fun h => (dvd_primeModulus_iff E S P hP).mpr (hC P hP h)) id,
    Or.inr⟩

/-- This is the omitted-primes condition for the enlarged modulus. -/
theorem not_dvd_largerModulus_iff (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (P : Ideal (𝓞 E)) (hP : Prime P) :
    ¬ P ∣ (C * primeModulus E S).val ↔ ∃ n, P.under (𝓞 K) = (V n).asIdeal :=
  (not_congr (dvd_largerModulus_iff hC P hP)).trans (not_dvd_primeModulus_iff E hcov P hP)

theorem rayResidue_largerModulus_eq (α : ℝ) :
    rayResidue (C * primeModulus E S) α = rayResidue (primeModulus E S) α :=
  rayResidue_eq_of_same_prime_divisors (dvd_largerModulus_iff hC) α

theorem rayResidue_largerModulus (α : ℝ) :
    rayResidue (C * primeModulus E S) α = α * ∏ v ∈ S, (extensionZeta E v)⁻¹ :=
  (rayResidue_largerModulus_eq hC α).trans (rayResidue_primeModulus E S α)

theorem rayResidue_largerModulus_pos {α : ℝ} (hα : 0 < α) :
    0 < rayResidue (C * primeModulus E S) α := by
  rw [rayResidue_largerModulus_eq hC]
  exact rayResidue_primeModulus_pos E S hα

theorem rayResidue_largerModulus_complex (α : ℝ) :
    (rayResidue (C * primeModulus E S) α : ℂ) =
      (α : ℂ) * ∏ v : S, (extensionZeta E v.val : ℂ)⁻¹ := by
  rw [rayResidue_largerModulus_eq hC]
  exact rayResidue_primeModulus_complex E S α

end Manin
