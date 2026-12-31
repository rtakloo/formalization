import Manin.AffineSection

/-! Lemma 6.2. The fiber in the local field is defined by reducing
the unique integral extension in a proper model. Its affine description
remembers the full residue point, not just the base coordinates. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u₅
variable {O A ι : Type u₅} [CommRing O] [IsLocalRing O] [CommRing A]
    [Algebra (MvPolynomial ι O) A] {X : Scheme.{u₅}}
    {p : X ⟶ Spec (.of O)} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial ι O) A).comp C)))
    (g : A →+* O ⧸ maximalIdeal O)

include hj in
theorem affine_section_equiv :
    ∃ E : EtalePoint ι g ≃ ↥(sectionFiber p (Spec.map (CommRingCat.ofHom g) ≫ j)),
      ∀ t, (E t).val.val = Spec.map (CommRingCat.ofHom t.hom) ≫ j := by
  choose e he using fun t : EtalePoint ι g => affine_section_exists j hj g t
  refine ⟨Equiv.ofBijective e ((Function.bijective_iff_existsUnique e).mpr ?_),he⟩
  intro x
  obtain ⟨t,ht,hu⟩ := affine_section_lift j hj g x
  refine ⟨t,Subtype.ext (Subtype.ext ((he t).trans ht)),?_⟩
  intro s hs
  apply hu
  rw [← he,hs]

variable [IsDomain O] [ValuationRing O] (K : Type u₅) [Field K]
    [Algebra O K] [IsFractionRing O K] [IsProper p]

def genericFiber (p : X ⟶ Spec (.of O)) [IsProper p] (a : Spec (.of (ResidueField O)) ⟶ X) :
    Set (ScalarPoint p (algebraMap O K)) :=
  (properSectionEquiv K p).symm ⁻¹' sectionFiber p a

include hj in
theorem affine_generic_equiv :
    ∃ E : EtalePoint ι g ≃ ↥(genericFiber K p (Spec.map (CommRingCat.ofHom g) ≫ j)),
      ∀ t, (E t).val.val = Spec.map (CommRingCat.ofHom ((algebraMap O K).comp t.hom)) ≫ j := by
  obtain ⟨e,he⟩ := affine_section_equiv j hj g
  let r := properSectionEquiv K p
  let s : Set (IntegralSection p) := sectionFiber p (Spec.map (CommRingCat.ofHom g) ≫ j)
  let L : ↥s ≃ ↥(r.symm ⁻¹' s) :=
    { toFun := fun x => ⟨r x,show r.symm (r x) ∈ s by rw [r.symm_apply_apply]; exact x.property⟩
      invFun := fun y => ⟨r.symm y,y.property⟩
      left_inv := fun x => Subtype.ext (r.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (r.apply_symm_apply y) }
  refine ⟨e.trans L,?_⟩
  intro t
  change Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ (e t).val.val = _
  rw [he,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]

end Manin
