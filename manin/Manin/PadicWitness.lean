import Manin.PadicModelTest
import Manin.PadicPrincipal

/-! Lemma 6.3. The point on the punctured orbit and its integral
section use the same étale lift. In particular the regular numerator
and the local equation can be evaluated in those coordinates. -/

namespace Manin

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Set

variable {p d : ℕ} [Fact p.Prime] {A T : Type} [CommRing A]
    [Algebra (PadicChartRing p d) A] {g : A →+* ℤ_[p] ⧸ maximalIdeal ℤ_[p]}
    {b : Fin (d - 1) → ℤ_[p]} {X : Scheme.{0}} {s : X ⟶ Spec (.of ℤ_[p])} [IsProper s]
    {c : Spec (.of A) ⟶ X}
    {η : T → ScalarPoint s (algebraMap ℤ_[p] ℚ_[p])}
    {V : Set (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))}
    {l : T → PadicTangents p d × ℤ_[p]}
    {L : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) →
      EtalePoint (Option (Fin (d - 1))) g}
    {E : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) → ↥V}
    (hc : c ≫ s = Spec.map (CommRingCat.ofHom ((algebraMap (PadicChartRing p d) A).comp C)))
    (hL : ∀ q P, (L q).hom (algebraMap (PadicChartRing p d) A P) =
      padicTranslatedEval P b q.val.1 q.val.2)
    (hE : ∀ q, (E q).val.val = Spec.map (CommRingCat.ofHom
      ((algebraMap ℤ_[p] ℚ_[p]).comp (L q).hom)) ≫ c)
    (hl : ∀ t ∈ η ⁻¹' V,
      ∃ q : ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}),
        q.val = l t ∧ (E q).val = η t ∧ q.val.2 ≠ 0)

include hc hL hE hl

theorem padic_orbit_witness (t : T) (ht : t ∈ η ⁻¹' V) :
    ∃ r : EtalePoint (Option (Fin (d - 1))) g,
      (η t).val = Spec.map (CommRingCat.ofHom ((algebraMap ℤ_[p] ℚ_[p]).comp r.hom)) ≫ c ∧
      ((properSectionEquiv ℚ_[p] s).symm (η t)).val = Spec.map (CommRingCat.ofHom r.hom) ≫ c ∧
      (∀ P, r.hom (algebraMap (PadicChartRing p d) A P) =
        padicTranslatedEval P b (l t).1 (l t).2) ∧
      r.hom (algebraMap (PadicChartRing p d) A (MvPolynomial.X none)) = (l t).2 ∧
      PadicInt.toZMod (l t).2 = 0 ∧ (l t).2 ≠ 0 := by
  obtain ⟨q, hq, he, hn⟩ := hl t ht
  have hx : (η t).val = Spec.map (CommRingCat.ofHom
      ((algebraMap ℤ_[p] ℚ_[p]).comp (L q).hom)) ≫ c := by
    rw [← he, hE]
  obtain ⟨y, hy⟩ := affine_section_exists c hc g (L q)
  have hs : (properSectionEquiv ℚ_[p] s).symm (η t) = y.val := by
    apply (properSectionEquiv ℚ_[p] s).symm_apply_eq.mpr
    apply Subtype.ext
    change (η t).val = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])) ≫ y.val.val
    rw [hx, hy, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  refine ⟨L q, hx, ?_, ?_⟩
  · rw [hs, hy]
  · rw [← hq]
    exact ⟨hL q, padic_model_normal (L q) (hL q), q.property.2, hn⟩

/-- A principal expression on the generic chart supplies the numerator
estimate on the contact set without choosing new lifts of the points. -/
theorem padic_orbit_principal_part [Algebra.FormallyEtale (PadicChartRing p d) A]
    {m : ℕ} {f : T → ℚ_[p]}
    (hb : ∀ P : PadicChartRing p d, g (algebraMap (PadicChartRing p d) A P) =
      Ideal.Quotient.mk (maximalIdeal ℤ_[p])
        (eval (fun i : Option (Fin (d - 1)) => i.elim 0 b) P))
    (a : A) (ha : g a ≠ 0)
    (hf : ∀ (t : T) (r : EtalePoint (Option (Fin (d - 1))) g),
      (η t).val = Spec.map (CommRingCat.ofHom ((algebraMap ℤ_[p] ℚ_[p]).comp r.hom)) ≫ c →
      r.hom (algebraMap (PadicChartRing p d) A (MvPolynomial.X none)) ≠ 0 →
      f t = (r.hom a : ℚ_[p]) /
        (r.hom (algebraMap (PadicChartRing p d) A (MvPolynomial.X none)) : ℚ_[p]) ^ m) :
    ∃ (B : PadicTangents p d → ℤ_[p] → ℤ_[p]) (z : ZMod p), z ≠ 0 ∧
      (∀ y, PadicNumerator (B y)) ∧ (∀ y, PadicInt.toZMod (B y 0) = z) ∧
      ∀ t ∈ padicContact (η ⁻¹' V) l, f t =
        (B (l t).1 (l t).2 : ℚ_[p]) / ((l t).2 : ℚ_[p]) ^ m := by
  let e : (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) ≃+* ZMod p := PadicInt.residueField
  let g' := e.toRingHom.comp g
  have hb' (P : PadicChartRing p d) : g' (algebraMap (PadicChartRing p d) A P) =
      PadicInt.toZMod (eval (fun i : Option (Fin (d - 1)) => i.elim 0 b) P) :=
    congrArg e (hb P)
  have ha' : g' a ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
  refine padic_etale_principal_part g' b hb' a ha' ?_
  intro t ht
  obtain ⟨r, hx, _, hP, hr, _, hn⟩ := padic_orbit_witness hc hL hE hl t ht.1
  refine ⟨r.hom, fun a => congrArg e (r.reduction a), hP, ?_⟩
  rw [hf t r hx (hr.trans_ne hn), hr]

end Manin
