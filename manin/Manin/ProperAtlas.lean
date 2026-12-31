import Manin.PlaceCell
import Manin.PlaceStratum

/-! Lemma 6.2. The metric coordinate identity on every adapted chart
supplies the geometric density hypotheses in the proper-model formula. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial IsDedekindDomain MeasureTheory Set
open scoped NumberField ENNReal
attribute [local instance] place_integer_compact

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {X U D : Scheme.{0}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]
    (u : U ⟶ X) (i : D ⟶ X)
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

/- The comparison is for all choices of transverse center with the
specified coordinate identities. No volume, inverse coordinate law on
the ambient space, or stability of a contact set is assumed. -/
set_option maxHeartbeats 1000000 in
def ModelFiberChart (μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))) (d : ℕ)
    (a : StratumPoint p u) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra (v.adicCompletionIntegers F) A) (_ : Algebra.FiniteType (v.adicCompletionIntegers F) A)
    (_ : Algebra (LocalPolynomial (v.adicCompletionIntegers F) d) A) (_ : Algebra.FormallyEtale (LocalPolynomial (v.adicCompletionIntegers F) d) A)
    (j : Spec (.of A) ⟶ X) (_ : IsOpenImmersion j)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers F) A)))
    (g : A →+* (v.adicCompletionIntegers F) ⧸ maximalIdeal (v.adicCompletionIntegers F)) (w : A)
    (m : Spec (.of (A ⧸ Ideal.span {algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)})) ⟶ D),
    algebraMap (v.adicCompletionIntegers F) A = (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A).comp C ∧
    Topology.IsOpenEmbedding (affineGenericMap (K := (v.adicCompletion F)) j hj) ∧
    (∀ r, g (algebraMap (v.adicCompletionIntegers F) A r) = residue (v.adicCompletionIntegers F) r) ∧
    Spec.map (CommRingCat.ofHom g) ≫ j = a.val ≫ u ∧
    g (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)) = 0 ∧
    IsPullback (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)})))) m j i ∧
    g w ≠ 0 ∧
    ∀ (b : Fin (d - 1) → (v.adicCompletionIntegers F))
      (L : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
      (E : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) ≃ₜ ↥(stratumFiber (v.adicCompletion F) p u a)),
      (∀ q, (L q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X none)) = q.val.2) →
      (∀ q k, (L q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers F) d) A (MvPolynomial.X (some k))) =
        b k + q.val.1 k) →
      (∀ q, (E q).val.val = Spec.map (CommRingCat.ofHom
        ((algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp (L q).hom)) ≫ j) →
      (((localDiskProduct (localIntegerHaar (v.adicCompletionIntegers F)) d).comap
        (Subtype.val : ↥(localDiskDomain (residue (v.adicCompletionIntegers F)) d) → _)).withDensity
        (fun q => ENNReal.ofReal ‖((L q).hom w : (v.adicCompletion F))‖)).map
        (fun q => (E q).val) = μ.restrict (stratumFiber (v.adicCompletion F) p u a)

variable [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 1400000 in
theorem model_chart_density {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))} {d : ℕ}
    {a : StratumPoint p u} (h : ModelFiberChart v p u i μ d a)
    (π : (v.adicCompletionIntegers F)) (hk : RingHom.ker (residue (v.adicCompletionIntegers F)) = Ideal.span {π}) :
    StratumDensity (v.adicCompletion F) p u i μ d π a := by
  obtain ⟨A,_,_,_,_,_,j,_,hj,g,w,m,hb,hmap,hg,ha,h₀,hd,hw,hμ⟩ := h
  obtain ⟨b,L,E,hN,hT,hE,_,hcell⟩ := place_stratum_cell v a i j hj hb hmap g hg ha h₀ hd
  exact hcell μ π w hk hw (hμ b L E hN hT hE)

theorem proper_atlas_mass [Mono u] [LocallyOfFiniteType (u ≫ p)] [QuasiCompact (u ≫ p)]
    {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))} [IsFiniteMeasure μ] (hne : μ univ ≠ 0)
    (h : ∀ a, ModelFiberChart v p u i μ d a) :
    Finite (StratumPoint p u) ∧ IsClopen (schemeContact (v.adicCompletion F) p u i) ∧
      IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ((μ univ)⁻¹ • μ).real (schemeContact (v.adicCompletion F) p u i) =
        (Nat.card (StratumPoint p u) : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) - 1) /
          ((Ideal.absNorm v.asIdeal : ℝ) ^ (d + 1) * μ.real univ) :=
  place_scheme_contact_mass v p u i hd hne (fun a => model_chart_density v p u i (h a))

end Manin
