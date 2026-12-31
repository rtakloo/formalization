import Manin.Stratum
import Manin.LocalAtlasMass

/-! Lemma 6.2. Assemble a common raw measure over the actual residue
points of the model stratum. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MeasureTheory Set
open scoped ENNReal
universe v₉
variable {O : Type v₉} [CommRing O] [IsDomain O] [ValuationRing O] [IsLocalRing O]
    (K : Type v₉) [Field K] [Algebra O K] [IsFractionRing O K]
    {X U D : Scheme.{v₉}} (p : X ⟶ Spec (.of O)) [IsProper p] (u : U ⟶ X) (i : D ⟶ X)
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    [TopologicalSpace (ScalarPoint p (algebraMap O K))]
    [MeasurableSpace (ScalarPoint p (algebraMap O K))]
    [BorelSpace (ScalarPoint p (algebraMap O K))]

def StratumDensity (μ : Measure (ScalarPoint p (algebraMap O K))) (d : ℕ) (π : O)
    (a : StratumPoint p u) : Prop :=
  IsClopen (stratumFiber K p u a) ∧ IsLocallyConstant (stratumSecond K p u a) ∧
  ∃ (E : ↥(localDiskDomain (residue O) d) ≃ₜ ↥(stratumFiber K p u a))
    (ρ : ↥(localDiskDomain (residue O) d) → ℝ≥0∞),
    (∀ q, modelFactors i (stratumSecond K p u a (E q)) ↔ π ^ 2 ∣ q.val.2) ∧
    (∀ q, ρ q = 1) ∧
    (((localDiskProduct (localIntegerHaar O) d).comap
      (Subtype.val : ↥(localDiskDomain (residue O) d) → _)).withDensity ρ).map
      (fun q => (E q).val) = μ.restrict (stratumFiber K p u a)

theorem stratum_contact_mass [Fintype (ResidueField O)] [Fintype (StratumPoint p u)] [Mono u]
    {μ : Measure (ScalarPoint p (algebraMap O K))} [IsFiniteMeasure μ]
    {d : ℕ} {π : O} (hπ : π ≠ 0) (hk : RingHom.ker (residue O) = Ideal.span {π})
    (hd : 1 ≤ d) (hne : μ univ ≠ 0) (h : ∀ a, StratumDensity K p u i μ d π a) :
    IsClopen (schemeContact K p u i) ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ((μ univ)⁻¹ • μ).real (schemeContact K p u i) =
        (Fintype.card (StratumPoint p u) : ℝ) * ((Fintype.card (ResidueField O) : ℝ) - 1) /
          ((Fintype.card (ResidueField O) : ℝ) ^ (d + 1) * μ.real univ) := by
  have he (x : O) : residue O x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  rw [stratum_contacts]
  exact local_atlas_mass residue_surjective hπ he hd hne (fun a => (h a).1)
    (stratum_disjoint K p u) (fun a => (h a).2.1) (fun _ => modelFactors i)
    (fun a => (h a).2.2)

end Manin
