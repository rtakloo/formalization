import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-! §6.2. On a principal chart, factoring a ring-valued point through
the divisor is equivalent to vanishing of its defining equation. -/

namespace Manin

open AlgebraicGeometry CategoryTheory

universe u

theorem divisor_chart_iff {X D : Scheme.{u}} {A T : Type u} [CommRing A] [CommRing T]
    {i : D ⟶ X} {j : Spec (.of A) ⟶ X} {a : A}
    {m : Spec (.of (A ⧸ Ideal.span {a})) ⟶ D}
    (h : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) m j i)
    (t : A →+* T) :
    (∃ y : Spec (.of T) ⟶ D, y ≫ i = Spec.map (CommRingCat.ofHom t) ≫ j) ↔ t a = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    have he := h.lift_fst (Spec.map (CommRingCat.ofHom t)) y hy.symm
    obtain ⟨k, hk⟩ := Spec.map_surjective (h.lift (Spec.map (CommRingCat.ofHom t)) y hy.symm)
    rw [← hk, ← Spec.map_comp] at he
    have ha := congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of T => f.hom a)
      (Spec.map_injective he)
    change k.hom (Ideal.Quotient.mk (Ideal.span {a}) a) = t a at ha
    have hz : Ideal.Quotient.mk (Ideal.span {a}) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hz, map_zero] at ha
    exact ha.symm
  · intro ha
    have hk : ∀ b ∈ Ideal.span {a}, t b = 0 := by
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [map_mul, ha, zero_mul]
    let k := Ideal.Quotient.lift (Ideal.span {a}) t hk
    refine ⟨Spec.map (CommRingCat.ofHom k) ≫ m, ?_⟩
    rw [Category.assoc, ← h.w, ← Category.assoc, ← Spec.map_comp]
    rfl

end Manin
