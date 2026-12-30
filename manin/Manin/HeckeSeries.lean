import Manin.NormFibers
import Manin.HeckeSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! §8, Lemma 8.1. Group the nonnegative twists by absolute norm.
The two twisted series use conjugate characters at the same parameter s.
Their values and that of the untwisted series are explicit inputs. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def heckeTerm (χ : PrimeToIdeal q → ℂ) (z : ℂ) (I : PrimeToIdeal q) : ℝ :=
  1 + (z * χ I).re

noncomputable def heckeCoeff (χ : PrimeToIdeal q → ℂ) (z : ℂ) (n : ℕ) : ℝ :=
  ∑ I ∈ normFiber q n, heckeTerm χ z I

theorem heckeCoeff_zero (χ : PrimeToIdeal q → ℂ) (z : ℂ) : heckeCoeff χ z 0 = 0 := by
  rw [heckeCoeff, normFiber_zero, Finset.sum_empty]

theorem heckeCoeff_nonneg {χ : PrimeToIdeal q → ℂ} {z : ℂ} (hχ : ∀ I, ‖χ I‖ = 1)
    (hz : z ∈ ({0, 1, Complex.I} : Set ℂ)) (n : ℕ) : 0 ≤ heckeCoeff χ z n :=
  Finset.sum_nonneg fun I _ => hecke_twist_nonneg hχ hz I

theorem sum_heckeTerm_normWindow (χ : PrimeToIdeal q → ℂ) (z : ℂ) (X : ℝ) :
    (∑ I ∈ normWindow q X, heckeTerm χ z I) = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, heckeCoeff χ z n :=
  sum_normWindow_eq_sum_normFiber q X (heckeTerm χ z)

variable {χ : PrimeToIdeal q → ℂ} {s Z L L' : ℂ}

/-- Group the three series by norm without conjugating the complex exponent. -/
theorem hasSum_heckeCoeff (z : ℂ)
    (hZ : HasSum (fun I : PrimeToIdeal q => (idealNorm I : ℂ) ^ (-s)) Z)
    (hL : HasSum (fun I => χ I * (idealNorm I : ℂ) ^ (-s)) L)
    (hL' : HasSum (fun I => star (χ I) * (idealNorm I : ℂ) ^ (-s)) L') :
    HasSum (fun n : ℕ => (heckeCoeff χ z n : ℂ) * (n : ℂ) ^ (-s))
      (Z + (z * L + star z * L') / 2) := by
  have ht := hZ.add (((hL.mul_left z).add (hL'.mul_left (star z))).div_const 2)
  refine (hasSum_normFiber q ht).congr_fun fun n => ?_
  rw [heckeCoeff, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [idealNorm, Complex.ofReal_natCast, (mem_normFiber q n I).mp hi,
    heckeTerm, Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj,
    Complex.star_def, map_mul]
  ring

/-- Absolute summability already follows from the untwisted series when
the character has norm one. -/
theorem summable_norm_heckeCoeff (z : ℂ) (hχ : ∀ I, ‖χ I‖ = 1)
    (hZ : Summable (fun I : PrimeToIdeal q => (idealNorm I : ℂ) ^ (-s))) :
    Summable (fun n : ℕ => ‖(heckeCoeff χ z n : ℂ) * (n : ℂ) ^ (-s)‖) := by
  have hL : Summable (fun I => χ I * (idealNorm I : ℂ) ^ (-s)) := by
    apply Summable.of_norm
    simpa only [norm_mul, hχ, one_mul] using hZ.norm
  have hL' : Summable (fun I => star (χ I) * (idealNorm I : ℂ) ^ (-s)) := by
    apply Summable.of_norm
    simpa only [norm_mul, Complex.star_def, Complex.norm_conj, hχ, one_mul] using hZ.norm
  exact (hasSum_heckeCoeff z hZ.hasSum hL.hasSum hL'.hasSum).summable.norm

end Manin
