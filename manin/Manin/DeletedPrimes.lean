import Manin.IdealTotient
import Manin.NumberFieldIdeals

/-! §3, Step 1. The order of the quotient unit group gives exactly
the deleted Euler product, independently of the conductor exponents. -/

namespace Manin

open MeasureTheory Topology Filter NumberField UniqueFactorizationMonoid
open scoped nonZeroDivisors Classical

variable {K H : Type*} [Field K] [NumberField K]
    {q : (Ideal (𝓞 K))⁰} {S : Finset (Ideal (𝓞 K))} {α : ℝ}

theorem rayResidue_eq_product (α : ℝ) (hq : ∀ p, p ∈ S ↔ Prime p ∧ p ∣ q.val) :
    rayResidue q α = α * ∏ p ∈ S, (1 - (Ideal.absNorm p : ℝ)⁻¹) := by
  have he : S = (factors q.val).toFinset :=
    Finset.ext fun p => (hq p).trans (mem_ideal_prime_factors q p).symm
  rw [he, ← ideal_totient_ratio, rayResidue, mul_div_assoc]

theorem tendsto_deleted_prime_series [Fintype H] [DecidableEq H] [CommGroup H]
    {c : PrimeToIdeal q → H} (hn : 2 ≤ Module.finrank ℚ K)
    (hq : ∀ p, p ∈ S ↔ Prime p ∧ p ∣ q.val)
    (he : RayClassEstimate q c α) (χ : H →* ℂ) [Decidable (χ = 1)]
    {ψ : ℝ → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ => ∑' I : PrimeToIdeal q,
      χ (c I) / (idealNorm I : ℂ) * ψ (Real.log (idealNorm I) - t))
      atTop (𝓝 ((if χ = 1 then ((α * ∏ p ∈ S, (1 - (Ideal.absNorm p : ℝ)⁻¹) : ℝ) : ℂ)
        else 0) * ∫ x, ψ x)) := by
  rw [← rayResidue_eq_product α hq]
  exact (tendsto_numberField_series hn he χ hc hk).2

end Manin
