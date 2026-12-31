import Manin.PlaceModelFiber
import Manin.PlaceDiskEquiv
import Manin.PlaceHaar
import Manin.LocalDiskTransport

/-! Lemma 6.2. On general residue classes all coordinates may be
shifted. The comparison is with the same measure as on the divisor. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial IsDedekindDomain MeasureTheory Set
open scoped NumberField ENNReal
attribute [local instance] place_integer_compact
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 1200000 in
def SmoothFiberChart (μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))) (d : ℕ)
    (a : ScalarPoint p (residue (v.adicCompletionIntegers F))) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra (v.adicCompletionIntegers F) A) (_ : Algebra.FiniteType (v.adicCompletionIntegers F) A)
    (_ : Algebra (LocalPolynomial (v.adicCompletionIntegers F) d) A) (_ : Algebra.FormallyEtale (LocalPolynomial (v.adicCompletionIntegers F) d) A)
    (j : Spec (.of A) ⟶ X) (_ : IsOpenImmersion j)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers F) A)))
    (g : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F)) (w : A),
    algebraMap (v.adicCompletionIntegers F) A = (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A).comp C ∧
    Topology.IsOpenEmbedding (affineGenericMap (K := (v.adicCompletion F)) j hj) ∧
    (∀ r, g (algebraMap (v.adicCompletionIntegers F) A r) = residue (v.adicCompletionIntegers F) r) ∧
    Spec.map (CommRingCat.ofHom g) ≫ j = a.val ∧ g w ≠ 0 ∧
    ∀ (b : Option (Fin (d - 1)) → (v.adicCompletionIntegers F))
      (L : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
      (E : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ ↥(genericFiber (v.adicCompletion F) p a.val)),
      (∀ q, (L q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)) = b none + q.val.2) →
      (∀ q k, (L q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X (some k))) =
        b (some k) + q.val.1 k) →
      (∀ q, (E q).val.val = Spec.map (CommRingCat.ofHom
        ((algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp (L q).hom)) ≫ j) →
      (((localDiskProduct (localIntegerHaar (v.adicCompletionIntegers F)) d).comap
        (Subtype.val : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → _)).withDensity
        (fun q => ENNReal.ofReal ‖((L q).hom w : (v.adicCompletion F))‖)).map
        (fun q => (E q).val) = μ.restrict (genericFiber (v.adicCompletion F) p a.val)

variable [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
set_option maxHeartbeats 1600000 in
theorem smooth_fiber_density {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))} {d : ℕ}
    {a : ScalarPoint p (residue (v.adicCompletionIntegers F))} (h : SmoothFiberChart v p μ d a) :
    IsClopen (genericFiber (v.adicCompletion F) p a.val) ∧
      ∃ (E : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ ↥(genericFiber (v.adicCompletion F) p a.val))
        (ρ : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → ℝ≥0∞),
        Measurable (fun q => (E q).val) ∧ (∀ q, ρ q = 1) ∧
        (((localDiskProduct (localIntegerHaar (v.adicCompletionIntegers F)) d).comap
          (Subtype.val : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → _)).withDensity ρ).map
          (fun q => (E q).val) = μ.restrict (genericFiber (v.adicCompletion F) p a.val) := by
  obtain ⟨A,_,_,_,_,_,j,_,hj,g,w,hb,hmap,hg,ha,hw,hμ⟩ := h
  obtain ⟨_,b,R,_,hR⟩ := place_etale_coordinates v (ι := Option (Fin (d - 1))) g
    (fun r => by rw [hb] at hg; exact hg r)
  have H := place_model_fiber v j hj hb hmap g hg
  rw [ha] at H
  obtain ⟨hV,J,hJ,_⟩ := H
  let L := (localResidueDiskEquiv (v.adicCompletionIntegers F) d).trans R
  refine ⟨hV,L.trans J,fun q => ENNReal.ofReal ‖((L q).hom w : (v.adicCompletion F))‖,
    measurable_subtype_coe.comp (L.trans J).measurable,?_,?_⟩
  · intro q
    exact (congrArg ENNReal.ofReal (place_etale_frame v (L q) hw)).trans ENNReal.ofReal_one
  · refine hμ b L (L.trans J) ?_ ?_ (fun q => hJ (L q))
    · intro q
      unfold L; rw [Homeomorph.trans_apply,hR,eval_X,local_residue_disk_equiv_none]
    · intro q k
      unfold L; rw [Homeomorph.trans_apply,hR,eval_X,local_residue_disk_equiv_some]

end Manin
