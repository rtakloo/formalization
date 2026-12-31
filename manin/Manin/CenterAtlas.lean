import Manin.ProperAtlas
import Manin.SmoothFiber
import Manin.MetricCenter

/-! Supply both comparisons from the local expression of the metric
for a single choice of lifted coordinates in each chart. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing MvPolynomial MeasureTheory Set
open scoped NumberField ENNReal
attribute [local instance] place_integer_compact

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {X U D : Scheme.{0}} {p : X ⟶ Spec (.of (v.adicCompletionIntegers F))} [IsProper p]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    {A : Type} [CommRing A] [Algebra (v.adicCompletionIntegers F) A] [Algebra.FiniteType (v.adicCompletionIntegers F) A]
    {d : ℕ} [Algebra (LocalPolynomial (v.adicCompletionIntegers F) d) A] [Algebra.FormallyEtale (LocalPolynomial (v.adicCompletionIntegers F) d) A]
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers F) A)))
    (hb : algebraMap (v.adicCompletionIntegers F) A = (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A).comp C)
    (hmap : Topology.IsOpenEmbedding (affineGenericMap (K := (v.adicCompletion F)) j hj))
    (g : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F))
    (hg : ∀ r, g (algebraMap (v.adicCompletionIntegers F) A r) = residue (v.adicCompletionIntegers F) r)
    {w : A} (hw : g w ≠ 0) {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))}

set_option maxHeartbeats 1400000 in
include hj hb hmap hg hw in
theorem smooth_chart_of_center {a : ScalarPoint p (residue (v.adicCompletionIntegers F))}
    (ha : Spec.map (CommRingCat.ofHom g) ≫ j = a.val)
    (h : CenterMetric v (d := d) j g w (μ.restrict (genericFiber (v.adicCompletion F) p a.val))) :
    SmoothFiberChart v p μ d a := by
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,inferInstance,hj,g,w,hb,hmap,hg,ha,hw,?_⟩
  intro b L E hN hT hE
  exact metric_at_center v j g w _ hw h _ L (fun q => (E q).val)
    (etale_disk_coordinates_eq L b hN hT) hE

set_option maxHeartbeats 1400000 in
include hj hb hmap hg hw in
theorem adapted_chart_of_center {u : U ⟶ X} {i : D ⟶ X} {a : StratumPoint p u}
    (ha : Spec.map (CommRingCat.ofHom g) ≫ j = a.val ≫ u)
    (h₀ : g (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)) = 0)
    {m : Spec (.of (A ⧸ Ideal.span {algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)})) ⟶ D}
    (hd : IsPullback (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)})))) m j i)
    (h : CenterMetric v (d := d) j g w (μ.restrict (stratumFiber (v.adicCompletion F) p u a))) :
    ModelFiberChart v p u i μ d a := by
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,inferInstance,hj,g,w,m,hb,hmap,hg,ha,h₀,hd,hw,?_⟩
  intro b L E hN hT hE
  refine metric_at_center v j g w _ hw h ((fun k => b k),0) L (fun q => (E q).val) ?_ hE
  intro q
  exact Prod.ext (funext (hT q)) ((hN q).trans (zero_add _).symm)

end Manin
