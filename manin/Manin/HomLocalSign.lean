import Manin.HomLocalArch
import Manin.HomLocalGlobal
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-! Proposition 13.1, local measures. The local characters at the archimedean places multiply
to exp(-2πi Tr(a)) on the number field, and the product over all places is one. -/
namespace Manin
open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NumberField FourierTransform

variable {K : Type*} [Field K] [NumberField K]

/-- The standard phase turns a finite sum into a product. -/
theorem hom_local_phase_sum {I : Type*} (T : Finset I) (f : I → ℝ) :
    𝐞 (∑ i ∈ T, f i) = ∏ i ∈ T, 𝐞 (f i) := by
  classical
  refine Finset.induction_on T ?_ fun {i T} hi ih => ?_
  · rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
  · rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- The trace is the sum over the archimedean places of the multiplicity times the real part. -/
theorem hom_local_trace_places (a : K) : ((Algebra.trace ℚ K a : ℚ) : ℝ) =
    ∑ w : InfinitePlace K, (mult w : ℝ) * (w.embedding a).re := by
  classical
  have h := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := a)
  rw [← Fintype.sum_equiv RingHom.equivRatAlgHom (fun φ : K →+* ℂ => φ a) _ fun _ => rfl] at h
  have h1 := congrArg Complex.re h
  rw [eq_ratCast, Complex.ratCast_re, Complex.re_sum] at h1
  rw [h1, ← Finset.univ.sum_fiberwise fun φ : K →+* ℂ => InfinitePlace.mk φ]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h2 : ∀ φ ∈ Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w,
      (φ a).re = (w.embedding a).re := by
    intro φ hφ
    have h3 := (Finset.mem_filter.mp hφ).2
    subst h3
    rcases embedding_mk_eq φ with h4 | h4
    · rw [h4]
    · rw [h4, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

open scoped Classical in
/-- The product of the archimedean characters at an element a of the number field is
exp(-2πi Tr(a)). -/
theorem hom_local_arch_product (a : K) :
    (∏ w : {w : InfinitePlace K // IsReal w},
      homLocalRealCharacter ((mixedEmbedding K a).1 w)) *
    (∏ w : {w : InfinitePlace K // IsComplex w},
      homLocalComplexCharacter ((mixedEmbedding K a).2 w)) =
        𝐞 (-((Algebra.trace ℚ K a : ℚ) : ℝ)) := by
  have h1 (w : {w : InfinitePlace K // IsReal w}) :
      homLocalRealCharacter ((mixedEmbedding K a).1 w) =
        𝐞 (-((mult w.1 : ℝ) * (w.1.embedding a).re)) := by
    rw [hom_local_real_character_apply, mixedEmbedding.mixedEmbedding_apply_isReal,
      mult_isReal, Nat.cast_one, one_mul, ← embedding_of_isReal_apply w.2, Complex.ofReal_re]
  have h2 (w : {w : InfinitePlace K // IsComplex w}) :
      homLocalComplexCharacter ((mixedEmbedding K a).2 w) =
        𝐞 (-((mult w.1 : ℝ) * (w.1.embedding a).re)) := by
    rw [hom_local_complex_character_apply, mixedEmbedding.mixedEmbedding_apply_isComplex,
      mult_isComplex, Algebra.trace_complex_apply, Nat.cast_ofNat]
  simp only [h1, h2]
  rw [← prod_eq_prod_mul_prod fun w : InfinitePlace K =>
    𝐞 (-((mult w : ℝ) * (w.embedding a).re)), hom_local_trace_places, ← Finset.sum_neg_distrib]
  exact (hom_local_phase_sum _ _).symm

open scoped Classical in
/-- The product of the local characters over all places is one on the number field. -/
theorem hom_local_total_product (a : K) :
    (∏ w : {w : InfinitePlace K // IsReal w},
      homLocalRealCharacter ((mixedEmbedding K a).1 w)) *
    (∏ w : {w : InfinitePlace K // IsComplex w},
      homLocalComplexCharacter ((mixedEmbedding K a).2 w)) *
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      homLocalCharacter v (algebraMap K (v.adicCompletion K) a)) = 1 := by
  rw [hom_local_arch_product, hom_local_character_product, ← AddChar.map_add_eq_mul,
    neg_add_cancel, AddChar.map_zero_eq_one]

end Manin
