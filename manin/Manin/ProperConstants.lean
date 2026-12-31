import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Corollary 6.4. Constancy of global regular functions on an integral
universally closed scheme. A rational point suffices over any field. -/

namespace Manin

open AlgebraicGeometry CategoryTheory

universe u

variable {K : Type u} [Field K] {X U : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [AlgebraicGeometry.IsIntegral X] [UniversallyClosed f]

/-- Over an algebraically closed base field the structural map identifies
the scalars with the entire ring of global sections. -/
theorem proper_constants_algClosed [IsAlgClosed K] :
    Function.Bijective ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := by
  have h : ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  exact IsAlgClosed.ringHom_bijective_of_isIntegral (k := K) _ h

/-- A rational point splits the structural map. Its evaluation on the
field of global sections is injective, hence inverse to the structural map. -/
theorem proper_constants_of_point (x : Spec (.of K) ⟶ X) (hx : x ≫ f = 𝟙 _) :
    Function.Bijective ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := by
  letI := (isField_of_universallyClosed K f).toField
  let a : K →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  let b : Γ(X, ⊤) →+* K := (x.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
  have h : b.comp a = RingHom.id K := by
    unfold a b
    rw [← CommRingCat.hom_comp, Category.assoc, ← Category.assoc f.appTop,
      ← Scheme.comp_appTop, hx, Scheme.id_appTop, Category.id_comp, Iso.inv_hom_id,
      CommRingCat.hom_id]
  exact ⟨a.injective, fun s => ⟨b s, b.injective (congrArg (fun g : K →+* K => g (b s)) h)⟩⟩

/-- Evaluation of any regular function agrees at all rational points. -/
theorem proper_eval_eq (x y : Spec (.of K) ⟶ X)
    (hx : x ≫ f = 𝟙 _) (hy : y ≫ f = 𝟙 _) (s : Γ(X, ⊤)) :
    x.appTop.hom s = y.appTop.hom s := by
  obtain ⟨c, rfl⟩ := (proper_constants_of_point f x hx).surjective s
  change ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ x.appTop).hom c =
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ y.appTop).hom c
  rw [← Scheme.comp_appTop, ← Scheme.comp_appTop, hx, hy]

/-- A regular function distinguished by two points of the open orbit
cannot be the restriction of a global regular function. -/
theorem no_global_extension_of_values (j : U ⟶ X) (x y : Spec (.of K) ⟶ U)
    (hx : (x ≫ j) ≫ f = 𝟙 _) (hy : (y ≫ j) ≫ f = 𝟙 _) {s : Γ(U, ⊤)}
    (hne : x.appTop.hom s ≠ y.appTop.hom s) :
    ¬ ∃ t : Γ(X, ⊤), j.appTop.hom t = s := by
  rintro ⟨t, rfl⟩
  exact hne (proper_eval_eq f (x ≫ j) (y ≫ j) hx hy t)

/-- Over an algebraically closed field one can instead test that the given
section lies outside the image of the scalar map on the orbit. -/
theorem no_global_extension_of_nonconstant [IsAlgClosed K] (j : U ⟶ X) {s : Γ(U, ⊤)}
    (hne : ∀ c : K, ((Scheme.ΓSpecIso (.of K)).inv ≫ (j ≫ f).appTop).hom c ≠ s) :
    ¬ ∃ t : Γ(X, ⊤), j.appTop.hom t = s := by
  rintro ⟨t, rfl⟩
  obtain ⟨c, rfl⟩ := (proper_constants_algClosed f).surjective t
  exact hne c rfl

end Manin
