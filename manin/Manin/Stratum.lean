import Manin.SchemeFiber
import Manin.LocalAtlas

/-! Lemma 6.2. Index the fibers by points of the smooth stratum
itself. A point lying in two affine charts contributes just once. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing
universe v₈
variable {O : Type v₈} [CommRing O] [IsDomain O] [ValuationRing O] [IsLocalRing O]
    (K : Type v₈) [Field K] [Algebra O K] [IsFractionRing O K]
    {X U D : Scheme.{v₈}} (p : X ⟶ Spec (.of O)) [IsProper p] (u : U ⟶ X)

abbrev StratumPoint (p : X ⟶ Spec (.of O)) (u : U ⟶ X) :=
  ScalarPoint (u ≫ p) (residue O)

def stratumFiber (a : StratumPoint p u) :
    Set (ScalarPoint p (algebraMap O K)) :=
  genericFiber K p (a.val ≫ u)

noncomputable def stratumSecond (a : StratumPoint p u) (x : ↥(stratumFiber K p u a)) :
    Spec (.of (O ⧸ maximalIdeal O ^ 2)) ⟶ X :=
  (properReduction K p (Ideal.Quotient.mk (maximalIdeal O ^ 2)) x.val).val

theorem stratum_disjoint [Mono u] :
    Pairwise (fun a b => Disjoint (stratumFiber K p u a) (stratumFiber K p u b)) := by
  intro a b hab
  exact generic_fiber_disjoint fun h => hab (Subtype.ext ((cancel_mono u).mp h))

theorem stratum_coverage (x : ScalarPoint p (algebraMap O K)) :
    modelFactors u (properReduction K p (residue O) x).val ↔
      ∃ a : StratumPoint p u, x ∈ stratumFiber K p u a := by
  constructor
  · rintro ⟨y,hy⟩
    have hc : y ≫ u ≫ p = Spec.map (CommRingCat.ofHom (residue O)) := by
      rw [← Category.assoc,hy]
      exact (properReduction K p (residue O) x).property
    exact ⟨⟨y,hc⟩,hy.symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.val,Eq.symm ha⟩

theorem stratum_contacts (i : D ⟶ X) :
    schemeContact K p u i =
      localContacts (stratumFiber K p u) (stratumSecond K p u) (fun _ => modelFactors i) := by
  ext x
  change (modelFactors u (properReduction K p (residue O) x).val ∧ _) ↔ _
  rw [stratum_coverage]
  exact ⟨fun ⟨⟨a,h⟩,hn⟩ => ⟨a,h,hn⟩,fun ⟨a,h,hn⟩ => ⟨⟨a,h⟩,hn⟩⟩

end Manin
