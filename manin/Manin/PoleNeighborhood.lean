import Mathlib.AlgebraicGeometry.FunctionField

/-! §6. Spread a pole expression at a stalk to an affine neighborhood,
inside any prescribed open containing the point. -/

namespace Manin
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]

theorem germ_to_field_of_section {W : X.Opens} [Nonempty W] (x : X) (hx : x ∈ W)
    (a : Γ(X, W)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hx a) =
      X.germToFunctionField W a := by
  change (X.presheaf.germ W x hx ≫
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom a = _
  rw [X.presheaf.germ_stalkSpecializes]

/-- Represent the uniformizer, the leading unit and its inverse together.
Equality at the stalk suffices for the product to equal one on the whole
common neighborhood, by integrality. -/
theorem pole_affine_neighborhood (x : X) {V : X.Opens} (hV : x ∈ V)
    (t : X.presheaf.stalk x) (u : (X.presheaf.stalk x)ˣ)
    (f : X.functionField) (m : ℕ)
    (h : f * algebraMap (X.presheaf.stalk x) X.functionField t ^ m =
      algebraMap (X.presheaf.stalk x) X.functionField (u : X.presheaf.stalk x)) :
    ∃ (W : X.Opens) (hx : x ∈ W) (_ : Nonempty W), IsAffineOpen W ∧ W ≤ V ∧
      ∃ a b : Γ(X, W), X.presheaf.germ W x hx a = t ∧
        X.presheaf.germ W x hx b = (u : X.presheaf.stalk x) ∧ IsUnit b ∧
        f * X.germToFunctionField W a ^ m = X.germToFunctionField W b := by
  obtain ⟨A, hxA, a₀, ha₀⟩ := X.presheaf.germ_exist x t
  obtain ⟨B, hxB, b₀, hb₀⟩ := X.presheaf.germ_exist x (u : X.presheaf.stalk x)
  obtain ⟨C, hxC, c₀, hc₀⟩ := X.presheaf.germ_exist x (↑(u⁻¹) : X.presheaf.stalk x)
  obtain ⟨W, hW, hx, hw⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_affine_open X)
    (show x ∈ V ⊓ A ⊓ B ⊓ C from ⟨⟨⟨hV, hxA⟩, hxB⟩, hxC⟩)
  obtain ⟨hw', hC⟩ := le_inf_iff.mp hw
  obtain ⟨hw'', hB⟩ := le_inf_iff.mp hw'
  obtain ⟨hWV, hA⟩ := le_inf_iff.mp hw''
  letI : Nonempty W := ⟨⟨x, hx⟩⟩
  let a := X.presheaf.map (homOfLE hA).op a₀
  let b := X.presheaf.map (homOfLE hB).op b₀
  let c := X.presheaf.map (homOfLE hC).op c₀
  have ha : X.presheaf.germ W x hx a = t :=
    (X.presheaf.germ_res_apply (homOfLE hA) x hx a₀).trans ha₀
  have hb : X.presheaf.germ W x hx b = (u : X.presheaf.stalk x) :=
    (X.presheaf.germ_res_apply (homOfLE hB) x hx b₀).trans hb₀
  have hc : X.presheaf.germ W x hx c = (↑(u⁻¹) : X.presheaf.stalk x) :=
    (X.presheaf.germ_res_apply (homOfLE hC) x hx c₀).trans hc₀
  refine ⟨W, hx, inferInstance, hW, hWV, a, b, ha, hb, isUnit_of_mul_eq_one b c ?_, ?_⟩
  · apply germ_injective_of_isIntegral X x hx
    change (X.presheaf.germ W x hx).hom (b * c) = (X.presheaf.germ W x hx).hom 1
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) hb hc).trans u.val_inv
  · rw [← germ_to_field_of_section x hx a, ← germ_to_field_of_section x hx b, ha, hb]
    exact h

end Manin
