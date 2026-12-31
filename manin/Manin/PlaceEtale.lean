import Manin.PlaceAdic
import Manin.EtaleCenter
import Manin.EtaleHomeo
import Manin.EtaleReduction

/-! Lemma 6.2. At a finite place, the full residue fiber of an affine
formally étale chart admits coordinates which preserve every vanishing
parameter. Full second reduction is locally constant. -/
namespace Manin
open IsDedekindDomain IsLocalRing MvPolynomial
open scoped NumberField
universe u₁
variable {K : Type u₁} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {ι A : Type u₁} [Finite ι] [CommRing A]
    [Algebra (MvPolynomial ι (v.adicCompletionIntegers K)) A]
    [Algebra.FormallyEtale (MvPolynomial ι (v.adicCompletionIntegers K)) A]

theorem place_etale_coordinates (g : A →+* (v.adicCompletionIntegers K) ⧸ maximalIdeal (v.adicCompletionIntegers K))
    (hg : ∀ r : v.adicCompletionIntegers K,
      g (algebraMap (MvPolynomial ι (v.adicCompletionIntegers K)) A (C r)) =
        residue (v.adicCompletionIntegers K) r) :
    IsLocallyConstant (fun t : EtalePoint ι g =>
      (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ 2)).comp t.hom) ∧
    ∃ (b : ι → v.adicCompletionIntegers K) (E : (ι → maximalIdeal (v.adicCompletionIntegers K)) ≃ₜ EtalePoint ι g),
      (∀ i, g (algebraMap (MvPolynomial ι (v.adicCompletionIntegers K)) A (X i)) = 0 → b i = 0) ∧
      ∀ x P, (E x).hom (algebraMap (MvPolynomial ι (v.adicCompletionIntegers K)) A P) =
        eval (fun i => b i + (x i).val) P := by
  letI := placeResidueFintype v
  haveI := place_integer_compact v
  haveI := place_adic_complete v
  obtain ⟨π,hπ,hk⟩ := place_uniformizer v
  have he (x : v.adicCompletionIntegers K) : residue (v.adicCompletionIntegers K) x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  have hr := residue_surjective (R := (v.adicCompletionIntegers K))
  constructor
  · apply etale_point_reduction_locallyConstant
    rw [ker_residue] at hk
    rw [hk,Ideal.span_singleton_pow]
    exact local_square_locallyConstant hr hπ he
  · have hi : IsClosed (maximalIdeal (v.adicCompletionIntegers K) : Set (v.adicCompletionIntegers K)) := by
      simpa only [← RingHom.mem_ker,ker_residue,Set.setOf_mem_eq] using
        (local_fiber_isClopen hr he 0).1
    obtain ⟨b,hb,hc⟩ := etale_center_exists (ι := ι) g hg
    obtain ⟨E,hE⟩ := etale_homeomorph hi g b hc
    exact ⟨b,E,hb,hE⟩

end Manin
