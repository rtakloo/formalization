import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! Lemma 6.2. The valuative criterion identifies the generic points
of a proper integral model with sections over the valuation ring. -/
namespace Manin
open AlgebraicGeometry CategoryTheory
universe u
variable {O : Type u} [CommRing O] {X : Scheme.{u}}

abbrev IntegralSection (p : X ⟶ Spec (.of O)) :=
  {x : Spec (.of O) ⟶ X // x ≫ p = 𝟙 _}

abbrev ScalarPoint (p : X ⟶ Spec (.of O)) {T : Type u} [CommRing T] (f : O →+* T) :=
  {x : Spec (.of T) ⟶ X // x ≫ p = Spec.map (CommRingCat.ofHom f)}

noncomputable def sectionPoint {p : X ⟶ Spec (.of O)} {T : Type u} [CommRing T]
    (f : O →+* T) (x : IntegralSection p) : ScalarPoint p f :=
  ⟨Spec.map (CommRingCat.ofHom f) ≫ x.val,by rw [Category.assoc,x.property,Category.comp_id]⟩

variable [IsDomain O] [ValuationRing O] (K : Type u) [Field K]
  [Algebra O K] [IsFractionRing O K] (p : X ⟶ Spec (.of O)) [IsProper p]

theorem proper_section_unique (t : ScalarPoint p (algebraMap O K)) :
    ∃! x : IntegralSection p, sectionPoint (algebraMap O K) x = t := by
  have h : IsProper p := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  let S : ValuativeCommSq p :=
    { R := O
      K := K
      i₁ := t.val
      i₂ := 𝟙 _
      commSq := ⟨by rw [t.property,Category.comp_id]⟩ }
  obtain ⟨u⟩ := h.1.1.1 S
  refine ⟨⟨u.default.l,u.default.fac_right⟩,Subtype.ext u.default.fac_left,?_⟩
  intro x hx
  let l : S.commSq.LiftStruct := ⟨x.val,congrArg Subtype.val hx,x.property⟩
  exact Subtype.ext (congrArg (fun t : S.commSq.LiftStruct => t.l) (u.uniq l))

noncomputable def properSectionEquiv :
    IntegralSection p ≃ ScalarPoint p (algebraMap O K) :=
  Equiv.ofBijective (sectionPoint (algebraMap O K))
    ((Function.bijective_iff_existsUnique _).mpr (proper_section_unique K p))

theorem proper_section_restrict (t : ScalarPoint p (algebraMap O K)) :
    sectionPoint (algebraMap O K) ((properSectionEquiv K p).symm t) = t :=
  (properSectionEquiv K p).apply_symm_apply t

end Manin
