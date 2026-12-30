import Manin.ArithmeticRows
import Manin.ExceptionalPrimes
import Manin.IdealCoordinates
import Manin.RowContacts

/-! §3. Identify the untwisted row for an extension field and its good
and exceptional Euler factors, using the same normalization throughout. -/

namespace Manin

open Filter Topology IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] (E : Type) [Field E] [NumberField E] [Algebra K E]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v) {α : ℝ}

noncomputable def fieldRow : PrimeRow :=
  arithmeticRow (not_dvd_primeModulus_iff E hcov) (fun _ => 1)

theorem fieldRow_correction (v : ℕ) :
    (∏ P : (fieldRow E hcov).primes v, (1 - rowWeight (placeNorm V) (fieldRow E hcov) v P)) =
      (extensionZeta E (V v) : ℂ)⁻¹ := by
  letI : Fintype ((V v).asIdeal.primesOver (𝓞 E)) := (fieldRow E hcov).finite v
  rw [extensionZeta_eq_localZetaFactor, ← correction_eq_inv_localZetaFactor]
  refine Finset.prod_congr rfl fun P _ => ?_
  change (1 : ℂ) - 1 / (((Ideal.absNorm (V v).asIdeal : ℝ) ^
    (V v).asIdeal.inertiaDeg P.val : ℝ) : ℂ) = 1 - (((Ideal.absNorm P.val : ℝ) : ℂ))⁻¹
  rw [one_div, ← Nat.cast_pow, ← relativePrime_absNorm P.property]

include hV in
theorem validRow_field_of_count
    (hc : Tendsto (fun X : ℝ => ((normWindow (primeModulus E S) X).card : ℝ) / X)
      atTop (𝓝 (rayResidue (primeModulus E S) α))) :
    ValidRow (placeNorm V) (fieldRow E hcov)
      ((α : ℂ) * ∏ v : S, (extensionZeta E v.val : ℂ)⁻¹) := by
  rw [← rayResidue_primeModulus_complex]
  have hm : IdealMultiplicative (fun _ : PrimeToIdeal (primeModulus E S) => (1 : ℂ)) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => (one_mul _).symm⟩
  have hn := fun _ : PrimeToIdeal (primeModulus E S) => (norm_one (α := ℂ)).le
  refine validRow_arithmetic (E := E) hV hcov (ψ := fun _ => 1) hn
    (eulerCoordinate_ideal hm hn hc ?_)
  simpa only [Function.comp_def, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_div,
    Complex.ofReal_natCast] using (Complex.continuous_ofReal.tendsto _).comp hc

include hV in
theorem validRow_field_of_estimate {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    {c : PrimeToIdeal (primeModulus E S) → H} (hn : 2 ≤ Module.finrank ℚ E)
    (he : RayClassEstimate (primeModulus E S) c α) :
    ValidRow (placeNorm V) (fieldRow E hcov)
      ((α : ℂ) * ∏ v : S, (extensionZeta E v.val : ℂ)⁻¹) :=
  validRow_field_of_count E hV hcov (tendsto_ray_class_count (rayClassCount_of_estimate hn he))

variable {I : Type*} [Fintype I] (F : I → Type) [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

theorem rowCorrection_field (v : ℕ) :
    rowCorrection (placeNorm V) (fun j => fieldRow (F j) hcov) v =
      (∏ j, (extensionZeta (F j) (V v) : ℂ))⁻¹ := by
  rw [rowCorrection, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ => fieldRow_correction (F j) hcov v

end Manin
