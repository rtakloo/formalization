import Manin.PlaceModelFiber
import Manin.StratumMass
import Manin.PlaceDiskEquiv

/-! Lemma 6.2. The affine chart on a proper model produces the
geometric fiber and the second-reduction test. Only the metric comparison
is needed to supply the individual measure law. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial IsDedekindDomain MeasureTheory
open scoped NumberField ENNReal
attribute [local instance] place_integer_compact

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {A : Type} {d : ℕ} [CommRing A] [Algebra (v.adicCompletionIntegers F) A]
    [Algebra.FiniteType (v.adicCompletionIntegers F) A]
    [Algebra (LocalPolynomial (v.adicCompletionIntegers F) d) A]
    [Algebra.FormallyEtale (LocalPolynomial (v.adicCompletionIntegers F) d) A]
    {X U D : Scheme.{0}} {p : X ⟶ Spec (.of (v.adicCompletionIntegers F))} [IsProper p]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 1600000 in
theorem place_stratum_cell {u : U ⟶ X} (a : StratumPoint p u) (i : D ⟶ X)
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers F) A)))
    (hb : algebraMap (v.adicCompletionIntegers F) A = (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A).comp C)
    (hmap : Topology.IsOpenEmbedding (affineGenericMap (K := (v.adicCompletion F)) j hj))
    (g : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F))
    (hg : ∀ r, g (algebraMap (v.adicCompletionIntegers F) A r) = residue (v.adicCompletionIntegers F) r)
    (ha : Spec.map (CommRingCat.ofHom g) ≫ j = a.val ≫ u)
    (h₀ : g (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)) = 0)
    {m : Spec (.of (A ⧸ Ideal.span {algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)})) ⟶ D}
    (hd : IsPullback (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)})))) m j i) :
    ∃ (b : Fin (d - 1) → (v.adicCompletionIntegers F))
      (L : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
      (E : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ ↥(stratumFiber (v.adicCompletion F) p u a)),
      (∀ q, (L q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)) = q.val.2) ∧
      (∀ q k, (L q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X (some k))) = b k + q.val.1 k) ∧
      (∀ q, (E q).val.val = Spec.map (CommRingCat.ofHom
        ((algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp (L q).hom)) ≫ j) ∧
      Measurable (fun q => (E q).val) ∧
      ∀ (μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))) (π : (v.adicCompletionIntegers F)) (w : A),
        RingHom.ker (residue (v.adicCompletionIntegers F)) = Ideal.span {π} → g w ≠ 0 →
        (((localDiskProduct (localIntegerHaar (v.adicCompletionIntegers F)) d).comap (Subtype.val : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → _)).withDensity
          (fun q => ENNReal.ofReal ‖((L q).hom w : (v.adicCompletion F))‖)).map
          (fun q => (E q).val) = μ.restrict (stratumFiber (v.adicCompletion F) p u a) →
        StratumDensity (v.adicCompletion F) p u i μ d π a := by
  obtain ⟨b,L,hN,hT⟩ := place_disk_equiv v g (d := d) (fun r => by
    rw [hb] at hg
    exact hg r) h₀
  have H := place_model_fiber v j hj hb hmap g hg
  rw [ha] at H
  obtain ⟨hV,J,hJ,hR,hz⟩ := H
  refine ⟨b,L,L.trans J,hN,hT,fun q => hJ (L q),
    measurable_subtype_coe.comp (L.trans J).measurable,?_⟩
  intro μ π w hπ hw hlaw
  refine ⟨hV,?_,L.trans J,fun q => ENNReal.ofReal ‖((L q).hom w : v.adicCompletion F)‖,?_,?_,hlaw⟩
  · have he : stratumSecond (v.adicCompletion F) p u a =
        (fun f : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F) ^ 2 =>
          Spec.map (CommRingCat.ofHom f) ≫ j) ∘
        (fun x => (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers F) ^ 2)).comp (J.symm x).hom) := by
      funext x
      obtain ⟨t,rfl⟩ := J.surjective x
      rw [Function.comp_apply,J.symm_apply_apply]
      exact hR t 2
    rw [he]
    exact hz.comp _
  · intro q
    change modelFactors i (properReduction (v.adicCompletion F) p (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers F) ^ 2))
      (J (L q)).val).val ↔ _
    rw [hR]
    refine (divisor_chart_iff hd _).trans ?_
    rw [RingHom.comp_apply,hN,Ideal.Quotient.eq_zero_iff_mem]
    rw [ker_residue] at hπ
    rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow,← hπ]
  · intro q
    exact (congrArg ENNReal.ofReal (place_etale_frame v (L q) hw)).trans ENNReal.ofReal_one

end Manin
