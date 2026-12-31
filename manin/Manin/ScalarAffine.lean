import Manin.ProperPoint
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.SetTheory.Cardinal.Finite

/-! §§3,6. The count on an open orbit identified over the base with
affine space is the corresponding power of the residue cardinality. -/

namespace Manin

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

variable {O k : Type u} [CommRing O] [CommRing k]

/-- Evaluation on the coordinate variables, with inverse given by polynomial
evaluation using the specified scalar morphism on the coefficients. -/
noncomputable def scalarAffineEquiv (f : O →+* k) (d : ℕ) :
    ScalarPoint (Spec.map (CommRingCat.ofHom (algebraMap O (MvPolynomial (Fin d) O)))) f ≃
      (Fin d → k) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap O (MvPolynomial (Fin d) O)))
  let F : ScalarPoint p f → Fin d → k := fun x i => (Spec.preimage x.val).hom (X i)
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · have hc (x : ScalarPoint p f) (a : O) : (Spec.preimage x.val).hom (C a) = f a := by
      have h := congrArg Spec.preimage x.property
      unfold p at h
      rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
      exact congrArg (fun q : CommRingCat.of O ⟶ CommRingCat.of k => q.hom a) h
    intro x y he
    have hxy : Spec.preimage x.val = Spec.preimage y.val :=
      CommRingCat.hom_ext (MvPolynomial.ringHom_ext
        (fun a => (hc x a).trans (hc y a).symm) (fun i => congrFun he i))
    exact Subtype.ext (by rw [← Spec.map_preimage x.val, hxy, Spec.map_preimage])
  · intro b
    have he : Spec.map (CommRingCat.ofHom (eval₂Hom f b)) ≫ p =
        Spec.map (CommRingCat.ofHom f) := by
      unfold p
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (eval₂Hom_C f b)))
    refine ⟨⟨Spec.map (CommRingCat.ofHom (eval₂Hom f b)), he⟩, ?_⟩
    funext i
    change (Spec.preimage (Spec.map (CommRingCat.ofHom (eval₂Hom f b)))).hom (X i) = b i
    rw [Spec.preimage_map, CommRingCat.hom_ofHom, eval₂Hom_X']

theorem scalar_affine_card (f : O →+* k) (d : ℕ) :
    Nat.card (ScalarPoint (Spec.map (CommRingCat.ofHom (algebraMap O (MvPolynomial (Fin d) O)))) f) =
      Nat.card k ^ d := by
  rw [Nat.card_congr (scalarAffineEquiv f d), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin]

/-- Scalar points are invariant under an isomorphism over the base. -/
noncomputable def scalarPointIso {U V : Scheme.{u}} {p : U ⟶ Spec (.of O)}
    {q : V ⟶ Spec (.of O)} (f : O →+* k) (e : U ≅ V) (he : e.hom ≫ q = p) :
    ScalarPoint p f ≃ ScalarPoint q f where
  toFun x := ⟨x.val ≫ e.hom, by rw [Category.assoc, he, x.property]⟩
  invFun y := ⟨y.val ≫ e.inv, by rw [Category.assoc, ← he, e.inv_hom_id_assoc, y.property]⟩
  left_inv x := Subtype.ext (by change (x.val ≫ e.hom) ≫ e.inv = x.val; simp)
  right_inv y := Subtype.ext (by change (y.val ≫ e.inv) ≫ e.hom = y.val; simp)

theorem scalar_affine_card_of_iso {U : Scheme.{u}} (p : U ⟶ Spec (.of O)) (f : O →+* k)
    (d : ℕ) (e : U ≅ Spec (.of (MvPolynomial (Fin d) O)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap O (MvPolynomial (Fin d) O))) = p) :
    Nat.card (ScalarPoint p f) = Nat.card k ^ d :=
  (Nat.card_congr (scalarPointIso f e he)).trans (scalar_affine_card f d)

end Manin
