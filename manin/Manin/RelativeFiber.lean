import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Logic.Equiv.Defs

/-! Lemma 9.1, Step 2. The equivariant leading-form projection splits on
points, and a weight vector is determined by its value on the identity fiber.
The argument applies to geometric points and to points over finite fields. -/

namespace Manin

variable {U T : Type*} [Group T] (act : U → T → U) (π : U → T)
    (h1 : ∀ u, act u 1 = u) (hmul : ∀ u b c, act (act u b) c = act u (b * c))
    (hπ : ∀ u b, π (act u b) = π u * b)

noncomputable def relativeFiberEquiv : U ≃ {z : U // π z = 1} × T where
  toFun u := (⟨act u (π u)⁻¹, by rw [hπ, mul_inv_cancel]⟩, π u)
  invFun p := act p.1.val p.2
  left_inv u := by
    change act (act u (π u)⁻¹) (π u) = u
    rw [hmul, inv_mul_cancel, h1]
  right_inv p := by
    have he : π (act p.1.val p.2) = p.2 := by rw [hπ, p.1.property, one_mul]
    refine Prod.ext ?_ he
    apply Subtype.ext
    change act (act p.1.val p.2) (π (act p.1.val p.2))⁻¹ = p.1.val
    rw [he, hmul, mul_inv_cancel, h1]

@[simp]
theorem relativeFiberEquiv_fst (u : U) :
    (relativeFiberEquiv act π h1 hmul hπ u).1.val = act u (π u)⁻¹ := rfl

@[simp]
theorem relativeFiberEquiv_snd (u : U) :
    (relativeFiberEquiv act π h1 hmul hπ u).2 = π u := rfl

@[simp]
theorem relativeFiberEquiv_symm (p : {z : U // π z = 1} × T) :
    (relativeFiberEquiv act π h1 hmul hπ).symm p = act p.1.val p.2 := rfl

/-- Translation by b identifies the identity fiber with the fiber over b. -/
noncomputable def relativeFiberAt (b : T) : {z : U // π z = 1} ≃ {u : U // π u = b} where
  toFun z := ⟨act z.val b, by rw [hπ, z.property, one_mul]⟩
  invFun u := ⟨act u.val b⁻¹, by rw [hπ, u.property, mul_inv_cancel]⟩
  left_inv z := by
    apply Subtype.ext
    change act (act z.val b) b⁻¹ = z.val
    rw [hmul, mul_inv_cancel, h1]
  right_inv u := by
    apply Subtype.ext
    change act (act u.val b⁻¹) b = u.val
    rw [hmul, inv_mul_cancel, h1]

@[simp]
theorem relativeFiberAt_apply (b : T) (z : {z : U // π z = 1}) :
    (relativeFiberAt act π h1 hmul hπ b z).val = act z.val b := rfl

@[simp]
theorem relativeFiberAt_symm (b : T) (u : {u : U // π u = b}) :
    ((relativeFiberAt act π h1 hmul hπ b).symm u).val = act u.val b⁻¹ := rfl

section

variable {K : Type*} [Monoid K] (χ : T →* K) {F : U → K}
    (hF : ∀ u b, F (act u b) = χ b * F u)

include hF in
theorem relative_weight_on_pair (z : {z : U // π z = 1}) (b : T) :
    F ((relativeFiberEquiv act π h1 hmul hπ).symm (z, b)) = χ b * F z.val :=
  hF z.val b

include hF in
theorem relative_weight_factor (u : U) :
    F u = χ (π u) * F (relativeFiberEquiv act π h1 hmul hπ u).1.val := by
  rw [relativeFiberEquiv_fst, ← hF, hmul, inv_mul_cancel, h1]

include h1 hmul hπ hF in
theorem relative_weight_constant_iff (c : K) :
    (∀ z : {z : U // π z = 1}, F z.val = c) ↔ ∀ u, F u = χ (π u) * c := by
  constructor
  · intro hc u
    exact (relative_weight_factor act π h1 hmul hπ χ hF u).trans
      (congrArg (χ (π u) * ·) (hc (relativeFiberEquiv act π h1 hmul hπ u).1))
  · intro hc z
    rw [hc, z.property, map_one, one_mul]

end

section

variable {K : Type*} [CommRing K] (χ : T →* K) {F : U → K}
    (hF : ∀ u b, F (act u b) = χ b * F u)

include h1 hmul hπ hF in
theorem relative_weight_constant_ne_zero {c : K}
    (hc : ∀ z : {z : U // π z = 1}, F z.val = c) (hne : ∃ u, F u ≠ 0) : c ≠ 0 := by
  obtain ⟨u, hu⟩ := hne
  intro h
  apply hu
  rw [(relative_weight_constant_iff act π h1 hmul hπ χ hF c).mp hc u, h, mul_zero]

include hπ hF in
theorem relative_weight_subtract (c : K) (u : U) (b : T) :
    F (act u b) - χ (π (act u b)) * c =
      χ b * (F u - χ (π u) * c) := by
  rw [hF, hπ, map_mul, mul_sub, mul_assoc, mul_left_comm (χ (π u)) (χ b) c]

end

end Manin
