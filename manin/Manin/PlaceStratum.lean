import Manin.StratumMass
import Manin.FiniteStratum
import Manin.PlaceHaar

/-! Lemma 6.2. The mass formula on a proper model at a finite place.
The stratum point count is the cardinality of the actual set of
residue-field morphisms. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing IsDedekindDomain MeasureTheory Set
open scoped NumberField
attribute [local instance] place_integer_compact

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {X U D : Scheme.{0}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]
    (u : U ⟶ X) (i : D ⟶ X) [Mono u] [LocallyOfFiniteType (u ≫ p)] [QuasiCompact (u ≫ p)]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 800000 in
theorem place_scheme_contact_mass {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))} [IsFiniteMeasure μ] (hne : μ univ ≠ 0)
    (h : ∀ (a : StratumPoint p u) (π : (v.adicCompletionIntegers F)), RingHom.ker (residue (v.adicCompletionIntegers F)) = Ideal.span {π} →
      StratumDensity (v.adicCompletion F) p u i μ d π a) :
    Finite (StratumPoint p u) ∧ IsClopen (schemeContact (v.adicCompletion F) p u i) ∧
      IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ((μ univ)⁻¹ • μ).real (schemeContact (v.adicCompletion F) p u i) =
        (Nat.card (StratumPoint p u) : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) - 1) /
          ((Ideal.absNorm v.asIdeal : ℝ) ^ (d + 1) * μ.real univ) := by
  letI := placeResidueFintype v
  haveI : Finite (StratumPoint p u) := finite_scalarPoint (u ≫ p) (residue (v.adicCompletionIntegers F))
  letI := Fintype.ofFinite (StratumPoint p u)
  obtain ⟨π,hπ,hk⟩ := place_uniformizer v
  refine ⟨inferInstance,?_⟩
  have hmass := stratum_contact_mass (v.adicCompletion F) p u i hπ hk hd hne (fun a => h a π hk)
  simpa only [← Nat.card_eq_fintype_card,place_residue_card] using hmass

end Manin
