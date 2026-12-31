import Manin.ProperPoint

/-! Lemma 6.2. Specialization of an integral section commutes with
any endomorphism of the model over its base. Properness transfers
this identity to points of the generic fiber. -/
namespace Manin
open AlgebraicGeometry CategoryTheory
universe u
variable {O T : Type u} [CommRing O] [CommRing T] {X : Scheme.{u}}
  {p : X ⟶ Spec (.of O)}

noncomputable def integralSectionAction (τ : X ⟶ X) (hτ : τ ≫ p = p)
    (x : IntegralSection p) : IntegralSection p :=
  ⟨x.val ≫ τ, by rw [Category.assoc, hτ, x.property]⟩

noncomputable def scalarPointAction (τ : X ⟶ X) (hτ : τ ≫ p = p)
    {f : O →+* T} (t : ScalarPoint p f) : ScalarPoint p f :=
  ⟨t.val ≫ τ, by rw [Category.assoc, hτ, t.property]⟩

theorem section_point_action (τ : X ⟶ X) (hτ : τ ≫ p = p)
    (f : O →+* T) (x : IntegralSection p) :
    sectionPoint f (integralSectionAction τ hτ x) =
      scalarPointAction τ hτ (sectionPoint f x) :=
  Subtype.ext (Category.assoc (Spec.map (CommRingCat.ofHom f)) x.val τ).symm

variable [IsDomain O] [ValuationRing O] (K : Type u) [Field K]
  [Algebra O K] [IsFractionRing O K] [IsProper p]

theorem proper_section_action (τ : X ⟶ X) (hτ : τ ≫ p = p)
    (t : ScalarPoint p (algebraMap O K)) :
    (properSectionEquiv K p).symm (scalarPointAction τ hτ t) =
      integralSectionAction τ hτ ((properSectionEquiv K p).symm t) := by
  apply (properSectionEquiv K p).injective
  rw [Equiv.apply_symm_apply]
  change _ = sectionPoint (algebraMap O K) _
  rw [section_point_action, proper_section_restrict]

noncomputable def properReduction (p : X ⟶ Spec (.of O)) [IsProper p] (f : O →+* T)
    (t : ScalarPoint p (algebraMap O K)) : ScalarPoint p f :=
  sectionPoint f ((properSectionEquiv K p).symm t)

theorem proper_reduction_action (τ : X ⟶ X) (hτ : τ ≫ p = p)
    (f : O →+* T) (t : ScalarPoint p (algebraMap O K)) :
    properReduction K p f (scalarPointAction τ hτ t) =
      scalarPointAction τ hτ (properReduction K p f t) := by
  unfold properReduction
  rw [proper_section_action, section_point_action]

end Manin
