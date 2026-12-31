import Manin.ModelHomeo
import Manin.ModelReduction
import Manin.PlaceResidueOpen
import Manin.PlaceEtale

/-! Lemma 6.2. On a proper model with local-field topology given by
affine charts, each smooth residue point with an affine étale chart
has a clopen geometric fiber with the expected second reduction. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial IsDedekindDomain
open scoped NumberField
universe w₄
variable {F : Type w₄} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {A ι : Type w₄} [CommRing A] [Finite ι] [Algebra (v.adicCompletionIntegers F) A]
    [Algebra.FiniteType (v.adicCompletionIntegers F) A]
    [Algebra (MvPolynomial ι (v.adicCompletionIntegers F)) A]
    [Algebra.FormallyEtale (MvPolynomial ι (v.adicCompletionIntegers F)) A]
    {X : Scheme.{w₄}} {p : X ⟶ Spec (.of (v.adicCompletionIntegers F))} [IsProper p]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 800000 in
theorem place_model_fiber (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers F) A)))
    (hb : algebraMap (v.adicCompletionIntegers F) A = (algebraMap (MvPolynomial ι (v.adicCompletionIntegers F)) A).comp C)
    (hmap : Topology.IsOpenEmbedding (affineGenericMap (K := (v.adicCompletion F)) j hj))
    (g : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F))
    (hg : ∀ a, g (algebraMap (v.adicCompletionIntegers F) A a) = residue (v.adicCompletionIntegers F) a) :
    IsClopen (genericFiber (v.adicCompletion F) p (Spec.map (CommRingCat.ofHom g) ≫ j)) ∧
    ∃ E : EtalePoint ι g ≃ₜ ↥(genericFiber (v.adicCompletion F) p (Spec.map (CommRingCat.ofHom g) ≫ j)),
      (∀ t, (E t).val.val = Spec.map (CommRingCat.ofHom ((algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp t.hom)) ≫ j) ∧
      (∀ t (n : ℕ), (properReduction (v.adicCompletion F) p (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers F) ^ n))
        (E t).val).val = Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers F) ^ n)).comp t.hom)) ≫ j) ∧
      IsLocallyConstant (fun x => (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers F) ^ 2)).comp (E.symm x).hom) := by
  letI := placeResidueFintype v
  haveI := place_integer_compact v
  obtain ⟨π,_,hk⟩ := place_uniformizer v
  have he (x : (v.adicCompletionIntegers F)) : residue (v.adicCompletionIntegers F) x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  have hi : IsClosed (maximalIdeal (v.adicCompletionIntegers F) : Set (v.adicCompletionIntegers F)) := by
    simpa only [← RingHom.mem_ker,ker_residue,Set.setOf_mem_eq] using
      (local_fiber_isClopen residue_surjective he 0).1
  haveI : CompactSpace (maximalIdeal (v.adicCompletionIntegers F)) := isCompact_iff_compactSpace.mp hi.isCompact
  have hgc (a : (v.adicCompletionIntegers F)) : g (algebraMap (MvPolynomial ι (v.adicCompletionIntegers F)) A (C a)) = residue (v.adicCompletionIntegers F) a := by
    rw [hb] at hg
    exact hg a
  obtain ⟨hz,_,e,_,_⟩ := place_etale_coordinates v (ι := ι) g hgc
  haveI : CompactSpace (EtalePoint ι g) := e.compactSpace
  obtain ⟨E,hE⟩ := generic_fiber_homeo j hj g hb (place_integer_embedding v).continuous hmap.continuous
  have hc := E.compactSpace
  have ho := generic_fiber_open j hj g hg (fun c => (place_residue_isClopen v c).2) hmap.isOpenMap
  refine ⟨⟨(isCompact_iff_compactSpace.mpr hc).isClosed,ho⟩,
    E,hE,?_,hz.comp_continuous E.symm.continuous⟩
  intro t n
  exact proper_reduction_chart j
    (hj.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hb)) _ t _ (hE t)

end Manin
