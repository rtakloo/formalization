import Manin.ModelAction
import Manin.AffineSection

/-! Lemma 6.2. All reductions of a point presented in one chart
are computed by reducing its coordinate homomorphism. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe w₃
variable {O A ι K T : Type w₃} [CommRing O] [IsLocalRing O] [CommRing A]
    [Algebra (MvPolynomial ι O) A] [Field K] [Algebra O K] [CommRing T]
    {X : Scheme.{w₃}} {p : X ⟶ Spec (.of O)} (j : Spec (.of A) ⟶ X)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial ι O) A).comp C)))
    [IsDomain O] [ValuationRing O] [IsFractionRing O K]
    [IsProper p] {g : A →+* O ⧸ maximalIdeal O}

include hj in
theorem proper_reduction_chart (f : O →+* T) (t : EtalePoint ι g)
    (x : ScalarPoint p (algebraMap O K))
    (hx : x.val = Spec.map (CommRingCat.ofHom ((algebraMap O K).comp t.hom)) ≫ j) :
    (properReduction K p f x).val = Spec.map (CommRingCat.ofHom (f.comp t.hom)) ≫ j := by
  obtain ⟨y,hy⟩ := affine_section_exists j hj g t
  have he : (properSectionEquiv K p).symm x = y.val := by
    apply (properSectionEquiv K p).symm_apply_eq.mpr
    apply Subtype.ext
    change x.val = Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ y.val.val
    rw [hx,hy,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  unfold properReduction
  rw [he]
  change Spec.map (CommRingCat.ofHom f) ≫ y.val.val = _
  rw [hy,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]

end Manin
