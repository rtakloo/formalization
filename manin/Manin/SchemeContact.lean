import Manin.ModelAction
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Lemma 6.2. First contact via the smooth stratum at first reduction
and failure to factor through the divisor at second reduction.
The latter is a scheme-theoretic test on a nonreduced base. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing
universe v₆
variable {X D U Y : Scheme.{v₆}}

def modelFactors (i : D ⟶ X) (x : Y ⟶ X) : Prop := ∃ y : Y ⟶ D, y ≫ i = x

theorem model_factors_map (i : D ⟶ X) (τ : X ⟶ X) (σ : D ⟶ D)
    (h : i ≫ τ = σ ≫ i) {x : Y ⟶ X} (hx : modelFactors i x) :
    modelFactors i (x ≫ τ) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨y ≫ σ,by rw [Category.assoc,Category.assoc,h]⟩

theorem model_factors_iff (i : D ⟶ X) (τ : X ≅ X)
    (σ σ' : D ⟶ D) (h : i ≫ τ.hom = σ ≫ i) (h' : i ≫ τ.inv = σ' ≫ i) (x : Y ⟶ X) :
    modelFactors i (x ≫ τ.hom) ↔ modelFactors i x := by
  refine ⟨fun hx => ?_,model_factors_map i τ.hom σ h⟩
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using
    model_factors_map i τ.inv σ' h' hx

variable {O : Type v₆} [CommRing O] [IsDomain O] [ValuationRing O] [IsLocalRing O]
    (K : Type v₆) [Field K] [Algebra O K] [IsFractionRing O K]
    (p : X ⟶ Spec (.of O)) [IsProper p]

def schemeContact (u : U ⟶ X) (i : D ⟶ X) : Set (ScalarPoint p (algebraMap O K)) :=
  {x | modelFactors u (properReduction K p (residue O) x).val ∧
    ¬ modelFactors i (properReduction K p (Ideal.Quotient.mk (maximalIdeal O ^ 2)) x).val}

theorem scheme_contact_stable (u : U ⟶ X) (i : D ⟶ X)
    (τ : X ≅ X) (hτ : τ.hom ≫ p = p)
    (ρ ρ' : U ⟶ U) (hu : u ≫ τ.hom = ρ ≫ u) (hu' : u ≫ τ.inv = ρ' ≫ u)
    (σ σ' : D ⟶ D) (hi : i ≫ τ.hom = σ ≫ i) (hi' : i ≫ τ.inv = σ' ≫ i)
    (x : ScalarPoint p (algebraMap O K)) :
    scalarPointAction τ.hom hτ x ∈ schemeContact K p u i ↔ x ∈ schemeContact K p u i := by
  simp only [schemeContact,Set.mem_setOf_eq,proper_reduction_action]
  exact and_congr (model_factors_iff u τ ρ ρ' hu hu' _)
    (not_congr (model_factors_iff i τ σ σ' hi hi' _))

end Manin
