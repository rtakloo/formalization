import Manin.LocalPullback
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Lemma 6.2. Compare equations in two model charts. The affine
transition may be defined only on a localization of the source chart.
The comparison of generic points is enough since the coefficient ring
embeds into the field of fractions. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u₆
variable {A B O K S : Type u₆} [CommRing A] [CommRing B] [CommRing O] [CommRing K]
    [CommRing S] [Algebra A S] {X : Scheme.{u₆}}
    (f : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (φ : B →+* S)
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap A S)) ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ j)
    {e : O →+* K} (he : Function.Injective e)
    (t : A →+* O) (u : B →+* O)
    (hx : Spec.map (CommRingCat.ofHom (e.comp t)) ≫ f = Spec.map (CommRingCat.ofHom (e.comp u)) ≫ j)

include hφ he hx in
theorem model_transition_eval (l : S →+* O) (hl : l.comp (algebraMap A S) = t) :
    l.comp φ = u := by
  have h : Spec.map (CommRingCat.ofHom ((e.comp l).comp φ)) ≫ j =
      Spec.map (CommRingCat.ofHom (e.comp u)) ≫ j := by
    rw [CommRingCat.ofHom_comp φ,Spec.map_comp,Category.assoc,← hφ,← Category.assoc,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,RingHom.comp_assoc,hl,hx]
  have h' := Spec.map_injective ((cancel_mono j).mp h)
  apply RingHom.ext
  intro b
  apply he
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') b

include hφ he hx in
theorem model_transition_span [IsLocalRing O] {s a : A} {b : B} [IsLocalization.Away s S]
    {g : A →+* O ⧸ maximalIdeal O} (ht : ∀ x, residue O (t x) = g x) (hs : g s ≠ 0)
    (hid : Ideal.span {algebraMap A S a} = Ideal.span {φ b}) :
    Ideal.span {t a} = Ideal.span {u b} := by
  have hu := model_transition_eval f j φ hφ he t u hx
    (localPullbackEval S t ht hs) (local_pullback_eval_comp S t ht hs)
  rw [← hu]
  exact local_pullback_span φ t ht hs hid

end Manin
