import Manin.DivisorIdeal
import Manin.ModelContact

/-! Lemma 6.2. A model action preserving a divisor transports its
equation ideal at each integral lift, also across different charts. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing
universe v₁₀
variable {X D : Scheme.{v₁₀}} {i : D ⟶ X}
    {A B O K : Type v₁₀} [CommRing A] [CommRing B] [CommRing O] [IsLocalRing O]
    [CommRing K] {j : Spec (.of A) ⟶ X} {k : Spec (.of B) ⟶ X} [IsOpenImmersion k]
    {a : A} {b : B}
    {m : Spec (.of (A ⧸ Ideal.span {a})) ⟶ D}
    {n : Spec (.of (B ⧸ Ideal.span {b})) ⟶ D}

theorem divisor_action_ideal
    (ha : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) m j i)
    (hb : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) n k i)
    (τ : X ≅ X) (σ σ' : D ⟶ D) (h : i ≫ τ.hom = σ ≫ i) (h' : i ≫ τ.inv = σ' ≫ i)
    {e : O →+* K} (he : Function.Injective e)
    {g : A →+* ResidueField O} {r : B →+* ResidueField O}
    (hg : Spec.map (CommRingCat.ofHom g) ≫ j ≫ τ.hom = Spec.map (CommRingCat.ofHom r) ≫ k)
    (t : A →+* O) (u : B →+* O) (ht : ∀ x, residue O (t x) = g x)
    (hx : Spec.map (CommRingCat.ofHom (e.comp t)) ≫ j ≫ τ.hom =
      Spec.map (CommRingCat.ofHom (e.comp u)) ≫ k) :
    Ideal.span {t a} = Ideal.span {u b} :=
  model_contact_ideal (j ≫ τ.hom) k he hg
    (fun _ _ φ hφ => divisor_ideal_transition ha hb τ σ σ' h h' _ φ hφ) t u ht hx

end Manin
