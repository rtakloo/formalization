import Manin.SchemeContact
import Manin.DivisorChart

/-! Lemma 6.2. The scheme-theoretic divisor, rather than just its
support, determines equality of principal ideals on chart overlaps. -/
namespace Manin
open AlgebraicGeometry CategoryTheory
universe u₈

theorem principal_ideal_by_quotients {S : Type*} [CommRing S] {a b : S}
    (h : ∀ I : Ideal S, Ideal.Quotient.mk I a = 0 ↔ Ideal.Quotient.mk I b = 0) :
    Ideal.span {a} = Ideal.span {b} := by
  simp only [Ideal.Quotient.eq_zero_iff_mem] at h
  exact le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr ((h _).mpr (Ideal.subset_span rfl)))
    ((Ideal.span_singleton_le_iff_mem _).mpr ((h _).mp (Ideal.subset_span rfl)))

variable {X D : Scheme.{u₈}} {i : D ⟶ X}
    {A B S : Type u₈} [CommRing A] [CommRing B] [CommRing S]
    {j : Spec (.of A) ⟶ X} {k : Spec (.of B) ⟶ X}
    {a : A} {b : B}
    {m : Spec (.of (A ⧸ Ideal.span {a})) ⟶ D}
    {n : Spec (.of (B ⧸ Ideal.span {b})) ⟶ D}

theorem divisor_ideal_transition
    (ha : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) m j i)
    (hb : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) n k i)
    (τ : X ≅ X) (σ σ' : D ⟶ D) (h : i ≫ τ.hom = σ ≫ i) (h' : i ≫ τ.inv = σ' ≫ i)
    (f : A →+* S) (g : B →+* S)
    (he : Spec.map (CommRingCat.ofHom f) ≫ j ≫ τ.hom =
      Spec.map (CommRingCat.ofHom g) ≫ k) :
    Ideal.span {f a} = Ideal.span {g b} := by
  apply principal_ideal_by_quotients
  intro I
  let r := Ideal.Quotient.mk I
  have hq : (Spec.map (CommRingCat.ofHom (r.comp f)) ≫ j) ≫ τ.hom =
      Spec.map (CommRingCat.ofHom (r.comp g)) ≫ k := by
    rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp]
    simp only [Category.assoc,he]
  refine (divisor_chart_iff ha (r.comp f)).symm.trans ?_
  refine (model_factors_iff i τ σ σ' h h' _).symm.trans ?_
  rw [hq]
  exact divisor_chart_iff hb (r.comp g)

end Manin
