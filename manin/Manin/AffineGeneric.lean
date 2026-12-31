import Manin.AffineValue
import Manin.GenericFiber
import Mathlib.Topology.Homeomorph.Lemmas

/-! Lemma 6.2. Describe reduction fibers in the local-field topology
from affine point charts and the proper model. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial
universe v₅
variable {O A ι K : Type v₅} [CommRing O] [IsLocalRing O] [CommRing A]
    [Algebra O A] [Field K] [Algebra O K] {X : Scheme.{v₅}}
    {p : X ⟶ Spec (.of O)} (j : Spec (.of A) ⟶ X)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap O A)))

noncomputable def affineGenericMap (x : AffineValue O A K) : ScalarPoint p (algebraMap O K) :=
  ⟨Spec.map (CommRingCat.ofHom x.hom) ≫ j,by
    have hc : x.hom.comp (algebraMap O A) = algebraMap O K := RingHom.ext x.constants
    rw [Category.assoc,hj,← Spec.map_comp,← CommRingCat.ofHom_comp,hc]⟩

variable [IsDomain O] [ValuationRing O] [IsFractionRing O K]
    [IsOpenImmersion j] [IsProper p] (g : A →+* O ⧸ maximalIdeal O)

include hj in
theorem affine_generic_image :
    affineGenericMap j hj '' {x : AffineValue O A K | ∃ f : A →+* O,
      (algebraMap O K).comp f = x.hom ∧ (residue O).comp f = g} =
      genericFiber K p (Spec.map (CommRingCat.ofHom g) ≫ j) := by
  ext t
  constructor
  · rintro ⟨x,⟨f,hf,hr⟩,rfl⟩
    have hc : f.comp (algebraMap O A) = RingHom.id O := by
      apply RingHom.ext
      intro a
      apply IsFractionRing.injective O K
      exact (RingHom.congr_fun hf (algebraMap O A a)).trans (x.constants a)
    let y : IntegralSection p := ⟨Spec.map (CommRingCat.ofHom f) ≫ j,by
      rw [Category.assoc,hj,← Spec.map_comp,← CommRingCat.ofHom_comp,hc,
        CommRingCat.ofHom_id,Spec.map_id]⟩
    have he : affineGenericMap j hj x = properSectionEquiv K p y := by
      apply Subtype.ext
      change Spec.map (CommRingCat.ofHom x.hom) ≫ j =
        Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map (CommRingCat.ofHom f) ≫ j
      rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hf]
    rw [he,genericFiber,Set.mem_preimage,Equiv.symm_apply_apply]
    change Spec.map (CommRingCat.ofHom (residue O)) ≫ Spec.map (CommRingCat.ofHom f) ≫ j = _
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hr]
  · intro ht
    let y := (properSectionEquiv K p).symm t
    have hr : Spec.map (CommRingCat.ofHom g) ≫ j =
        Spec.map (CommRingCat.ofHom (residue O)) ≫ y.val := Eq.symm ht
    obtain ⟨u,⟨hu,he⟩,_⟩ := local_factor_of_residue j y.val _ hr
    obtain ⟨φ,rfl⟩ := Spec.map_surjective u
    have hc : φ.hom.comp (algebraMap O A) = RingHom.id O := by
      have e := y.property
      rw [← hu,Category.assoc,hj,← Spec.map_comp,← Spec.map_id,Spec.map_inj] at e
      exact congrArg CommRingCat.Hom.hom e
    let x : AffineValue O A K := ⟨(algebraMap O K).comp φ.hom,fun a =>
      congrArg (algebraMap O K) (RingHom.congr_fun hc a)⟩
    rw [← Spec.map_comp,Spec.map_inj] at he
    refine ⟨x,⟨φ.hom,rfl,congrArg CommRingCat.Hom.hom he⟩,?_⟩
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom ((algebraMap O K).comp φ.hom)) ≫ j = t.val
    rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
    change Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map φ ≫ j = _
    rw [hu]
    exact congrArg Subtype.val ((properSectionEquiv K p).apply_symm_apply t)

variable [TopologicalSpace K] [TopologicalSpace (ScalarPoint p (algebraMap O K))]

include hj in
theorem generic_fiber_open [Algebra.FiniteType O A]
    (hg : ∀ a, g (algebraMap O A a) = residue O a)
    (ho : ∀ c, IsOpen (algebraMap O K '' {s | residue O s = c}))
    (hj' : IsOpenMap (affineGenericMap (K := K) j hj)) :
    IsOpen (genericFiber K p (Spec.map (CommRingCat.ofHom g) ≫ j)) := by
  rw [← affine_generic_image j hj g]
  exact hj' _ (affine_value_open (IsFractionRing.injective O K) ho hg)

end Manin
