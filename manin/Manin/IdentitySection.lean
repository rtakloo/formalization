import Manin.ProperConstants

/-! Corollary 6.4. A nonzero function on the orbit that vanishes at the
identity cannot extend to a regular function on the compactification. -/

namespace Manin

open AlgebraicGeometry CategoryTheory

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [AlgebraicGeometry.IsIntegral X] [UniversallyClosed f]
    {V : X.Opens} {s : Γ(X, V)}

/-- A point over K identifies global functions with constants. Any unital
evaluation on V is injective on the image of these constants. -/
theorem no_extension_of_zero_evaluation (x : Spec (.of K) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (ev : Γ(X, V) →+* K) (hs : s ≠ 0) (hzero : ev s = 0) :
    ¬ ∃ t : Γ(X, ⊤), X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t = s := by
  rintro ⟨t, ht⟩
  obtain ⟨c, rfl⟩ := (proper_constants_of_point f x hx).surjective t
  let a : K →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  let b : Γ(X, ⊤) →+* Γ(X, V) := (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
  change b (a c) = s at ht
  have hc : c = 0 := (ev.comp (b.comp a)).injective (by
    rw [map_zero]
    exact (congrArg ev ht).trans hzero)
  rw [hc, map_zero, map_zero] at ht
  exact hs ht.symm

/-- The point lies in V. Its pullback of s is zero as a section over Spec K. -/
theorem no_extension_of_identity (x : Spec (.of K) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (hV : ⊤ ≤ x ⁻¹ᵁ V) (hs : s ≠ 0) (hzero : (x.appLE V ⊤ hV).hom s = 0) :
    ¬ ∃ t : Γ(X, ⊤), X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t = s := by
  apply no_extension_of_zero_evaluation f x hx
    ((Scheme.ΓSpecIso (.of K)).hom.hom.comp (x.appLE V ⊤ hV).hom) hs
  rw [RingHom.comp_apply, hzero, map_zero]

end Manin
