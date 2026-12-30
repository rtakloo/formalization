import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Lemma 5.1. A rational polynomial one-parameter family has integral
coordinates for all integral parameters at all but finitely many places. -/

namespace Manin
open Filter IsDedekindDomain Polynomial
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Clearing the denominator of one coefficient excludes only finitely many
places, by finiteness of the prime support of its denominator ideal. -/
theorem cofinite_coefficient_integral (a : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      algebraMap K (v.adicCompletion K) a ∈ v.adicCompletionIntegers K := by
  change ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
    (a : v.adicCompletion K) ∈ v.adicCompletionIntegers K
  simp only [eventually_cofinite, HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K,
    HeightOneSpectrum.adicCompletion, Valued.valuedCompletion_apply, not_le]
  exact HeightOneSpectrum.Support.finite (𝓞 K) a

/-- Uniformity in the local parameter follows by first controlling all
coefficients on the finite support of the polynomial. -/
theorem cofinite_polynomial_integral (P : Polynomial K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ t ∈ v.adicCompletionIntegers K, aeval t P ∈ v.adicCompletionIntegers K := by
  have hc : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ n ∈ P.support,
      algebraMap K (v.adicCompletion K) (P.coeff n) ∈ v.adicCompletionIntegers K :=
    (eventually_all_finset P.support).mpr fun n _ => cofinite_coefficient_integral (P.coeff n)
  filter_upwards [hc] with v hv t ht
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum]
  exact sum_mem fun n hn => mul_mem (hv n hn) (pow_mem ht n)

variable {ι : Type*} [Finite ι]

/-- One finite exceptional set works for every coordinate and all integral t. -/
theorem cofinite_polynomial_family_integral (P : ι → Polynomial K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ t ∈ v.adicCompletionIntegers K, ∀ i, aeval t (P i) ∈ v.adicCompletionIntegers K := by
  have hc : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ i,
      ∀ t ∈ v.adicCompletionIntegers K, aeval t (P i) ∈ v.adicCompletionIntegers K :=
    eventually_all.mpr fun i => cofinite_polynomial_integral (P i)
  filter_upwards [hc] with v hv t ht i
  exact hv i t ht

/-- For h(t) = exp(tξ) the geometric inputs are polynomiality in the chosen
coordinates and the integral model's membership criterion at good places. -/
theorem cofinite_exp_line_mem {G : HeightOneSpectrum (𝓞 K) → Type*}
    (P : ι → Polynomial K) (coord : ∀ v, G v → ι → v.adicCompletion K)
    (h : ∀ v, v.adicCompletion K → G v) (U : ∀ v, Set (G v))
    (hpoly : ∀ᶠ v in cofinite, ∀ t i, coord v (h v t) i = aeval t (P i))
    (hU : ∀ᶠ v in cofinite, ∀ x, (∀ i, coord v x i ∈ v.adicCompletionIntegers K) → x ∈ U v) :
    ∀ᶠ v in cofinite, ∀ t ∈ v.adicCompletionIntegers K, h v t ∈ U v := by
  filter_upwards [cofinite_polynomial_family_integral P, hpoly, hU] with v hv he hu t ht
  apply hu
  intro i
  rw [he]
  exact hv t ht i

end Manin
