import Manin.ProperPoint
import Manin.LocalFactor
import Manin.EtalePoint

/-! Lemma 6.2. A whole fiber of reduction on integral sections lies
in any affine open chart containing its prescribed residue point. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u₄
variable {O A ι : Type u₄} [CommRing O] [IsLocalRing O] [CommRing A]
    [Algebra (MvPolynomial ι O) A] {X : Scheme.{u₄}}
    {p : X ⟶ Spec (.of O)} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial ι O) A).comp C)))
    (g : A →+* O ⧸ maximalIdeal O)

def sectionFiber (p : X ⟶ Spec (.of O)) (a : Spec (.of (ResidueField O)) ⟶ X) :
    Set (IntegralSection p) :=
  {x | (sectionPoint (residue O) x).val = a}

include hj in
omit [IsOpenImmersion j] in
theorem affine_section_exists (t : EtalePoint ι g) :
    ∃ x : ↥(sectionFiber p (Spec.map (CommRingCat.ofHom g) ≫ j)),
      x.val.val = Spec.map (CommRingCat.ofHom t.hom) ≫ j := by
  have hc : t.hom.comp ((algebraMap (MvPolynomial ι O) A).comp C) = RingHom.id O :=
    RingHom.ext t.constants
  have hr : (residue O).comp t.hom = g := RingHom.ext t.reduction
  have hp : (Spec.map (CommRingCat.ofHom t.hom) ≫ j) ≫ p = 𝟙 _ := by
    rw [Category.assoc,hj,← Spec.map_comp,← CommRingCat.ofHom_comp,hc,
      CommRingCat.ofHom_id,Spec.map_id]
  refine ⟨⟨⟨_,hp⟩,?_⟩,rfl⟩
  change Spec.map (CommRingCat.ofHom (residue O)) ≫
    (Spec.map (CommRingCat.ofHom t.hom) ≫ j) = _
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hr]

include hj in
theorem affine_section_lift
    (x : ↥(sectionFiber p (Spec.map (CommRingCat.ofHom g) ≫ j))) :
    ∃! t : EtalePoint ι g, Spec.map (CommRingCat.ofHom t.hom) ≫ j = x.val.val := by
  obtain ⟨y,⟨hy,hr⟩,_⟩ := local_factor_of_residue j x.val.val
    (Spec.map (CommRingCat.ofHom g)) x.property.symm
  obtain ⟨φ,rfl⟩ := Spec.map_surjective y
  have he : (residue O).comp φ.hom = g := by
    rw [← Spec.map_comp,Spec.map_inj] at hr
    exact congrArg CommRingCat.Hom.hom hr
  have hc : φ.hom.comp ((algebraMap (MvPolynomial ι O) A).comp C) = RingHom.id O := by
    have e := x.val.property
    rw [← hy,Category.assoc,hj,← Spec.map_comp,← Spec.map_id,Spec.map_inj] at e
    exact congrArg CommRingCat.Hom.hom e
  refine ⟨⟨φ.hom,RingHom.congr_fun he,RingHom.congr_fun hc⟩,hy,?_⟩
  intro s hs
  apply etale_point_ext
  have ht := Spec.map_injective ((cancel_mono j).mp (hs.trans hy.symm))
  exact congrArg CommRingCat.Hom.hom ht

end Manin
