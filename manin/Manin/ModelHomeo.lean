import Manin.AffineGeneric
import Manin.EtaleHomeo

/-! Lemma 6.2. For the local-field topology it suffices that the map
on all affine points is continuous and open. On a fixed residue fiber
compactness supplies continuity of the inverse. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial
universe w₂
variable {O A ι K : Type w₂} [CommRing O] [IsLocalRing O] [CommRing A]
    [Algebra O A] [Algebra (MvPolynomial ι O) A] [Field K] [Algebra O K]
    {X : Scheme.{w₂}} {p : X ⟶ Spec (.of O)} (j : Spec (.of A) ⟶ X)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap O A)))
    [IsDomain O] [ValuationRing O] [IsFractionRing O K]
    [IsOpenImmersion j] [IsProper p] (g : A →+* O ⧸ maximalIdeal O)
    [TopologicalSpace O] [TopologicalSpace K]
    [TopologicalSpace (ScalarPoint p (algebraMap O K))] [T2Space (ScalarPoint p (algebraMap O K))]

include hj in
theorem generic_fiber_homeo [CompactSpace (EtalePoint ι g)]
    (hb : algebraMap O A = (algebraMap (MvPolynomial ι O) A).comp C)
    (hc : Continuous (algebraMap O K))
    (hcj : Continuous (affineGenericMap (K := K) j hj)) :
    ∃ E : EtalePoint ι g ≃ₜ ↥(genericFiber K p (Spec.map (CommRingCat.ofHom g) ≫ j)),
      ∀ t, (E t).val.val = Spec.map (CommRingCat.ofHom ((algebraMap O K).comp t.hom)) ≫ j := by
  obtain ⟨e,he⟩ := affine_generic_equiv j
    (hj.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hb)) g K
  let F : EtalePoint ι g → AffineValue O A K := fun t =>
    ⟨(algebraMap O K).comp t.hom,fun r => by
      rw [hb,RingHom.comp_apply,RingHom.comp_apply,t.constants]⟩
  have hf : Continuous F := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun a => hc.comp (etale_point_continuous a)
  have hE : Continuous e := by
    apply continuous_induced_rng.mpr
    have h : (Subtype.val ∘ e) = affineGenericMap j hj ∘ F :=
      funext fun t => Subtype.ext (he t)
    rw [h]
    exact hcj.comp hf
  exact ⟨hE.homeoOfEquivCompactToT2,he⟩

end Manin
