import Manin.Coordinates
import Manin.DeletedPrimes

/-! §3, Lemma 3.3, Step 1. Prime coordinates of ideals away from the
modulus. The finite-order case uses the specified ray class estimate.
For a unitary twist the three common mean values of Lemma 8.1 remain inputs. -/

namespace Manin

open Filter Topology
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

section Ray

variable {H : Type*} [Fintype H] [DecidableEq H] {c : PrimeToIdeal q → H} {α : ℝ}

/-- The untwisted weight does not require any multiplication law on the labels. -/
theorem eulerCoordinate_ray_trivial [Nonempty H] (hn : 2 ≤ Module.finrank ℚ K)
    (he : RayClassEstimate q c α) :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => 1 / (idealNorm (primeToIdealOfPrime P) : ℂ)) (rayResidue q α : ℂ) := by
  have hcnt := rayClassCount_of_estimate hn he
  have hm : IdealMultiplicative (fun _ : PrimeToIdeal q => (1 : ℂ)) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => (one_mul _).symm⟩
  exact eulerCoordinate_ideal hm (fun _ => (norm_one (α := ℂ)).le)
    (tendsto_ray_class_count hcnt) (tendsto_ray_class_trivial hcnt)

variable [CommGroup H]

theorem eulerCoordinate_of_rayClassCount (hc : IdealMultiplicative c)
    (hcnt : RayClassCount (normWindow q) c α) (χ : H →* ℂ) [Decidable (χ = 1)] :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (c (primeToIdealOfPrime P)) / (idealNorm (primeToIdealOfPrime P) : ℂ))
      (if χ = 1 then (α : ℂ) else 0) :=
  eulerCoordinate_ideal (idealMultiplicative_comp hc χ) (fun I => (norm_ray_character χ (c I)).le)
    (tendsto_ray_class_count hcnt) (tendsto_ray_character hcnt χ)

theorem eulerCoordinate_of_rayClassEstimate (hn : 2 ≤ Module.finrank ℚ K)
    (he : RayClassEstimate q c α) (hc : IdealMultiplicative c)
    (χ : H →* ℂ) [Decidable (χ = 1)] :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (c (primeToIdealOfPrime P)) / (idealNorm (primeToIdealOfPrime P) : ℂ))
      (if χ = 1 then (rayResidue q α : ℂ) else 0) :=
  eulerCoordinate_of_rayClassCount hc (rayClassCount_of_estimate hn he) χ

theorem eulerCoordinate_ray_nontrivial (hn : 2 ≤ Module.finrank ℚ K)
    (he : RayClassEstimate q c α) (hc : IdealMultiplicative c)
    {χ : H →* ℂ} (hχ : χ ≠ 1) :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (c (primeToIdealOfPrime P)) / (idealNorm (primeToIdealOfPrime P) : ℂ)) 0 := by
  classical
  simpa only [if_neg hχ] using eulerCoordinate_of_rayClassEstimate hn he hc χ

theorem eulerCoordinate_deletedPrimes {S : Finset (Ideal (𝓞 K))} (hn : 2 ≤ Module.finrank ℚ K)
    (hq : ∀ p, p ∈ S ↔ Prime p ∧ p ∣ q.val)
    (he : RayClassEstimate q c α) (hc : IdealMultiplicative c)
    (χ : H →* ℂ) [Decidable (χ = 1)] :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (c (primeToIdealOfPrime P)) / (idealNorm (primeToIdealOfPrime P) : ℂ))
      (if χ = 1 then ((α * ∏ p ∈ S, (1 - (Ideal.absNorm p : ℝ)⁻¹) : ℝ) : ℂ) else 0) := by
  rw [← rayResidue_eq_product α hq]
  exact eulerCoordinate_of_rayClassEstimate hn he hc χ

end Ray

theorem eulerCoordinate_hecke {χ : PrimeToIdeal q → ℂ} {ρ : ℝ}
    (hm : IdealMultiplicative χ) (hn : ∀ I, ‖χ I‖ = 1)
    (h : ∀ z ∈ ({0, 1, Complex.I} : Set ℂ),
      Tendsto (fun X : ℝ => (∑ i ∈ normWindow q X, (1 + (z * χ i).re)) / X) atTop (𝓝 ρ)) :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ)) 0 := by
  obtain ⟨hcnt, hχ⟩ := tendsto_hecke_split h
  exact eulerCoordinate_ideal hm (fun I => (hn I).le) hcnt hχ

end Manin
