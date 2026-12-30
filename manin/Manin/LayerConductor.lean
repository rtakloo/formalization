import Manin.LayerIntegral
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.DedekindDomain.Different

/-! Lemma 5.1. From the annihilator criterion for the local character
to separation of nonintegral arguments at all but finitely many places. -/

namespace Manin
open Filter IsDedekindDomain
open scoped NumberField nonZeroDivisors

/-- The different of a number field is nonzero because the dual of the
unit fractional ideal under the trace pairing is nonzero. -/
theorem numberField_different_ne_bot (K : Type*) [Field K] [NumberField K] :
    differentIdeal ℤ (𝓞 K) ≠ ⊥ := by
  have hn : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ ≠ 0 :=
    inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  intro hd
  exact hn (by rw [← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), hd, FractionalIdeal.coeIdeal_bot])

variable {K : Type*} [Field K] [NumberField K]

/-- Fix a single nonzero d in D. Away from the finitely many denominators
of its inverse, integrality of d x implies integrality of x. -/
theorem cofinite_integral_of_ideal_mul {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ x : v.adicCompletion K,
      (∀ d ∈ D, algebraMap (𝓞 K) (v.adicCompletion K) d * x ∈ v.adicCompletionIntegers K) →
      x ∈ v.adicCompletionIntegers K := by
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  let a := algebraMap (𝓞 K) K d
  have ha : a ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hd0
  filter_upwards [cofinite_coefficient_integral a⁻¹] with v hv x hx
  have hdx : algebraMap K (v.adicCompletion K) a * x ∈ v.adicCompletionIntegers K := hx d hd
  rw [map_inv₀] at hv
  have h := mul_mem hv hdx
  rwa [inv_mul_cancel_left₀ ((map_ne_zero (algebraMap K (v.adicCompletion K))).mpr ha)] at h

/-- Only the inclusion of the annihilator in the inverse different is
needed from Tate's local character theory. -/
theorem cofinite_layer_conductor (θ : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    (D : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K))
    (htate : ∀ v : HeightOneSpectrum (𝓞 K), ∀ x : v.adicCompletion K,
      (∀ t ∈ v.adicCompletionIntegers K, θ v (t * x) = 1) →
      ∀ d ∈ D v, d * x ∈ v.adicCompletionIntegers K)
    (hdiff : ∀ v, ∀ d ∈ differentIdeal ℤ (𝓞 K),
      algebraMap (𝓞 K) (v.adicCompletion K) d ∈ D v) :
    ∀ᶠ v in cofinite, ∀ x ∉ v.adicCompletionIntegers K,
      ∃ t ∈ v.adicCompletionIntegers K, θ v (t * x) ≠ 1 := by
  filter_upwards [cofinite_integral_of_ideal_mul (numberField_different_ne_bot K)] with v hv x hx
  by_contra! hn
  exact hx (hv x (fun d hd => htate v x hn _ (hdiff v d hd)))

end Manin
