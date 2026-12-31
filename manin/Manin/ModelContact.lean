import Manin.ModelTransition
import Manin.ChartOverlap

/-! Lemma 6.2. Come to a common principal open before comparing two
local boundary equations. This also applies to the composite of an
affine chart with a model endomorphism. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u₇
variable {A B O K : Type u₇} [CommRing A] [CommRing B] [CommRing O] [IsLocalRing O]
    [CommRing K] {X : Scheme.{u₇}}
    (f : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    {e : O →+* K} (he : Function.Injective e)
    {g : A →+* ResidueField O} {h : B →+* ResidueField O}

include he in
theorem model_contact_ideal
    (hg : Spec.map (CommRingCat.ofHom g) ≫ f = Spec.map (CommRingCat.ofHom h) ≫ j)
    {a : A} {b : B}
    (hd : ∀ s : A, g s ≠ 0 → ∀ φ : B →+* Localization.Away s,
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫ f =
        Spec.map (CommRingCat.ofHom φ) ≫ j →
      Ideal.span {algebraMap A (Localization.Away s) a} = Ideal.span {φ b})
    (t : A →+* O) (u : B →+* O) (ht : ∀ x, residue O (t x) = g x)
    (hx : Spec.map (CommRingCat.ofHom (e.comp t)) ≫ f =
      Spec.map (CommRingCat.ofHom (e.comp u)) ≫ j) :
    Ideal.span {t a} = Ideal.span {u b} := by
  obtain ⟨s,hs,φ,hφ⟩ := chart_overlap f j hg
  exact model_transition_span f j φ hφ he t u hx ht hs (hd s hs φ hφ)

end Manin
