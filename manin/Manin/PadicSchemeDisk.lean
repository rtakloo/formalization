import Manin.PadicOrbit
import Manin.PadicWitness
import Manin.PadicCompact

/-! Lemma 6.3. The normal of the model divisor gives both the
puncture and the order-one test on the pulled-back orbit measure. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Set MeasureTheory Topology

variable {p d : ℕ} [Fact p.Prime] {A T : Type} [CommRing A]
    [Algebra (PadicChartRing p d) A] {g : A →+* ℤ_[p] ⧸ maximalIdeal ℤ_[p]}
    {b : Fin (d - 1) → ℤ_[p]} {X U D G W : Scheme.{0}}
    {s : X ⟶ Spec (.of ℤ_[p])} [IsProper s]
    {u : U ⟶ X} {i : D ⟶ X} [SurjectiveOnStalks i] {c : Spec (.of A) ⟶ X}
    {m : Spec (.of (A ⧸ Ideal.span {(algebraMap (PadicChartRing p d) A (MvPolynomial.X none))})) ⟶ D}
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [TopologicalSpace (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))]
    [MeasurableSpace (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))]
    [BorelSpace (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {η : T → ScalarPoint s (algebraMap ℤ_[p] ℚ_[p])}
    {V : Set (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))}
    {μ : Measure (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))} {ω : Measure T}

set_option maxHeartbeats 1400000 in
theorem padic_scheme_disk
    (hc : c ≫ s = Spec.map (CommRingCat.ofHom ((algebraMap (PadicChartRing p d) A).comp C)))
    (hg : modelFactors u (Spec.map (CommRingCat.ofHom g) ≫ c))
    (hd : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {(algebraMap (PadicChartRing p d) A (MvPolynomial.X none))})))) m c i)
    (j : G ⟶ X) [IsOpenImmersion j] (w : W ⟶ X) [SurjectiveOnStalks w] [IsProper (w ≫ s)]
    (hcover : ∀ a : X, a ∈ range j.base ∨ a ∈ range i.base ∨ a ∈ range w.base)
    (hdisj : Disjoint (range u.base) (range w.base))
    (hji : Disjoint (range j.base) (range i.base))
    (hj : IsOpenEmbedding η) (hr : range η = range (scalarPointMap s j (algebraMap ℤ_[p] ℚ_[p])))
    (hv : IsOpen V)
    (L : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) →
      EtalePoint (Option (Fin (d - 1))) g)
    (E : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) ≃ₜ ↥V)
    (hL : ∀ q P, (L q).hom (algebraMap (PadicChartRing p d) A P) =
      padicTranslatedEval P b q.val.1 q.val.2)
    (hE : ∀ q, (E q).val.val = Spec.map (CommRingCat.ofHom
      ((algebraMap ℤ_[p] ℚ_[p]).comp (L q).hom)) ≫ c)
    (hm : ω.map η = μ.restrict (range η))
    (hlaw : (((padicTangentMeasure (padicHaar p) d).prod (padicHaar p)).comap
      (Subtype.val : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) → _)).map
        (fun q => (E q).val) = μ.restrict V) :
    ∃ (k : PadicTangents p d × ℤ_[p] → T) (l : T → PadicTangents p d × ℤ_[p]),
      PadicDisk ω (η ⁻¹' V) (padicTangentMeasure (padicHaar p) d) (padicHaar p) k l (padicPunctured p) ∧
      ContinuousOn k (univ ×ˢ padicOrderOne p) ∧ ContinuousOn l (η ⁻¹' V) ∧
      (∀ t ∈ η ⁻¹' V, η t ∈ schemeContact ℚ_[p] s u i ↔ (l t).2 ∈ padicOrderOne p) ∧
      ∀ t ∈ η ⁻¹' V, ∃ q : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}),
        q.val = l t ∧ (E q).val = η t ∧ q.val.2 ≠ 0 := by
  haveI := padic_haar_probability p
  haveI : IsFiniteMeasure (padicTangentMeasure (padicHaar p) d) := by
    unfold padicTangentMeasure
    infer_instance
  haveI := padic_zero_fiber_compact p
  haveI : SecondCountableTopology (PadicZeroFiber p) := inferInstance
  haveI : BorelSpace (PadicZeroFiber p) :=
    Subtype.borelSpace {x : ℤ_[p] | PadicInt.toZMod x = 0}
  haveI : BorelSpace (PadicTangents p d) := Pi.borelSpace
  haveI : Nonempty (PadicTangents p d) := ⟨fun _ => ⟨0,map_zero _⟩⟩
  have horb : ∀ q, (E q).val ∈ range η ↔ q.val.2 ≠ 0 := by
    intro q
    rw [hr]
    exact padic_scheme_orbit (L q) (hL q) hc hg hd (E q).val (hE q) j w hcover hdisj hji
  obtain ⟨k,l,hk,hkc,hlc,hl⟩ := padic_disk_on_orbit hj hv E horb hm hlaw
  refine ⟨k,l,hk,hkc,hlc,?_,hl⟩
  intro t ht
  obtain ⟨r,hx,_,hp,_,hz,_⟩ := padic_orbit_witness hc hL hE hl t ht
  exact padic_scheme_order r hp hc hg hd (η t) hx hz

end Manin
