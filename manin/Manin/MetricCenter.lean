import Manin.EtaleShift
import Manin.ProperPoint
import Manin.PlaceHaar

/-! Lemma 6.2. One expression for the metric in coordinates suffices.
Any lift of the center is allowed, even for the normal coordinate. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing MeasureTheory Set
open scoped NumberField ENNReal
attribute [local instance] place_integer_compact

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {X : Scheme.{0}} {p : X ⟶ Spec (.of (v.adicCompletionIntegers F))}
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    {A : Type} [CommRing A] {d : ℕ} [Algebra (LocalPolynomial (v.adicCompletionIntegers F) d) A]
    (j : Spec (.of A) ⟶ X) (g : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F)) (w : A)
    (ν : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))))

set_option maxHeartbeats 800000 in
def CenterMetric : Prop :=
  ∃ (b : (Fin (d - 1) → (v.adicCompletionIntegers F)) × (v.adicCompletionIntegers F))
    (L : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
    (t : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))),
    (∀ q, etaleDiskCoordinates (L q) = b + q.val) ∧
    (∀ q, (t q).val = Spec.map (CommRingCat.ofHom ((algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp (L q).hom)) ≫ j) ∧
    Measurable t ∧
    (((localDiskProduct (localIntegerHaar (v.adicCompletionIntegers F)) d).comap
      (Subtype.val : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → _)).withDensity
      (fun q => ENNReal.ofReal ‖((L q).hom w : (v.adicCompletion F))‖)).map t = ν

set_option maxHeartbeats 1300000 in
theorem metric_at_center (hw : g w ≠ 0) (h : CenterMetric v (d := d) j g w ν)
    (b : (Fin (d - 1) → (v.adicCompletionIntegers F)) × (v.adicCompletionIntegers F))
    (L : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
    (t : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))
    (hL : ∀ q, etaleDiskCoordinates (L q) = b + q.val)
    (ht : ∀ q, (t q).val = Spec.map (CommRingCat.ofHom ((algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp (L q).hom)) ≫ j) :
    (((localDiskProduct (localIntegerHaar (v.adicCompletionIntegers F)) d).comap
      (Subtype.val : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → _)).withDensity
      (fun q => ENNReal.ofReal ‖((L q).hom w : (v.adicCompletion F))‖)).map t = ν := by
  obtain ⟨c,E,u,hE,hu,hmeas,hν⟩ := h
  letI := placeResidueFintype v
  obtain ⟨π,_,hk⟩ := place_uniformizer v
  have he (x : (v.adicCompletionIntegers F)) : residue (v.adicCompletionIntegers F) x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  have h₀ := (local_fiber_isClopen residue_surjective he 0).2.measurableSet
  refine Eq.trans ?_ hν
  refine etale_chart_pushforward h₀ L E hL hE t u hmeas ?_ ?_ ?_
  · intro q s hqs
    exact Subtype.ext (by rw [ht,hu,hqs])
  · intro q
    exact (congrArg ENNReal.ofReal (place_etale_frame v (L q) hw)).trans ENNReal.ofReal_one
  · intro q
    exact (congrArg ENNReal.ofReal (place_etale_frame v (E q) hw)).trans ENNReal.ofReal_one

end Manin
