import Manin.PlaceHaar
import Manin.UnitaryTest

/-! §8, Lemma 8.1. The finite-place test is compactly supported.
The same holds for the product on the finite adèles. -/

namespace Manin

open NumberField IsDedekindDomain Filter
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem valuation_integer_compact (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  isCompact_iff_compactSpace.mpr (place_integer_compact v)

theorem valuation_test_compact (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (v : HeightOneSpectrum (𝓞 K)) :
    HasCompactSupport (unitaryLocalTest q χ v) :=
  unitary_test_compact q χ v (valuation_integer_compact v)

theorem valuation_finite_integer_compact (K : Type) [Field K] [NumberField K] :
    IsCompact {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ v.adicCompletionIntegers K} := by
  let R (v : HeightOneSpectrum (𝓞 K)) := v.adicCompletion K
  let O (v : HeightOneSpectrum (𝓞 K)) : Set (R v) := v.adicCompletionIntegers K
  haveI : ∀ v, CompactSpace ↥(O v) := fun v => place_integer_compact v
  have hc : IsCompact (Set.range (RestrictedProduct.structureMap R O cofinite)) :=
    isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous
  rw [RestrictedProduct.range_structureMap] at hc
  exact hc

theorem valuation_finite_test_compact (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) :
    HasCompactSupport (fun x : FiniteAdeleRing (𝓞 K) K => ∏ᶠ v, unitaryLocalTest q χ v (x v)) := by
  refine HasCompactSupport.intro (valuation_finite_integer_compact K) ?_
  intro x hx
  obtain ⟨v, hv⟩ := not_forall.mp (show ¬ ∀ v, x v ∈ v.adicCompletionIntegers K from hx)
  exact finprod_eq_zero (fun w => unitaryLocalTest q χ w (x w)) v
    (unitary_test_outside χ v hv) (unitary_test_support q χ x)

end Manin
