import Manin.BiquadClasses
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Torsion
import Mathlib.SetTheory.Cardinal.Finite

/-! Example 9.3. The fixed classes of functions modulo constants,
represented by functions normalized at zero. -/
namespace Manin

variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

noncomputable def biquadNormalize (f : V → A) (x : V) : A := f x - f 0

theorem biquad_normalize_eq_iff (f g : V → A) :
    biquadNormalize f = biquadNormalize g ↔ ∃ a : A, ∀ x, f x - g x = a := by
  constructor
  · intro h
    refine ⟨f 0 - g 0, fun x => ?_⟩
    have hx : f x - f 0 = g x - g 0 := congrFun h x
    calc
      _ = (f x - f 0) - (g x - g 0) + (f 0 - g 0) := by abel
      _ = _ := by rw [hx, sub_self, zero_add]
  · rintro ⟨a, ha⟩
    funext x
    change f x - f 0 = g x - g 0
    calc
      _ = (f x - g x) - (f 0 - g 0) + (g x - g 0) := by abel
      _ = _ := by rw [ha, ha, sub_self, zero_add]

def BiquadInvariant (f : V → A) : Prop :=
  f 0 = 0 ∧ ∀ g x, f (x + g) - f g = f x

theorem biquad_normalize_invariant (f : V → A) :
    BiquadInvariant (biquadNormalize f) ↔
      ∀ g : V, ∃ a : A, ∀ x, f (x + g) - f x = a := by
  simp only [BiquadInvariant, biquadNormalize, sub_self, eq_self_iff_true, true_and,
    sub_sub_sub_cancel_right]
  constructor
  · intro h g
    refine ⟨f g - f 0, fun x => ?_⟩
    calc
      _ = (f (x + g) - f g) - (f x - f 0) + (f g - f 0) := by abel
      _ = _ := by rw [h g x, sub_self, zero_add]
  · intro h g x
    obtain ⟨a, ha⟩ := h g
    have h0 : f g - f 0 = a := by simpa only [zero_add] using ha 0
    calc
      _ = (f (x + g) - f x) - (f g - f 0) + (f x - f 0) := by abel
      _ = _ := by rw [ha, h0, sub_self, zero_add]

noncomputable def biquadInvariantEquiv (V A : Type*) [AddCommGroup V] [AddCommGroup A] :
    {f : V → A // BiquadInvariant f} ≃ (V →+ A) where
  toFun f := {
    toFun := f.val
    map_zero' := f.property.1
    map_add' := fun x y => sub_eq_iff_eq_add.mp (f.property.2 y x) }
  invFun f := ⟨f, map_zero f, fun g x => by rw [map_add, add_sub_cancel_right]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := AddMonoidHom.ext (fun _ => rfl)

theorem biquad_hom_double (f : BiquadFour →+ A) (x : BiquadFour) :
    f x + f x = 0 := by
  have hd : ∀ y : BiquadFour, y + y = 0 := by decide
  rw [← map_add, hd, map_zero]

noncomputable def biquadTwoHom (a : {a : A // a + a = 0}) : ZMod 2 →+ A where
  toFun x := if x = 0 then 0 else a.val
  map_zero' := if_pos rfl
  map_add' x y := by
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide, a.property]

noncomputable def biquadHomEquiv (A : Type*) [AddCommGroup A] :
    (BiquadFour →+ A) ≃ {a : A // a + a = 0} × {a : A // a + a = 0} where
  toFun f := (⟨f (1,0), biquad_hom_double f _⟩, ⟨f (0,1), biquad_hom_double f _⟩)
  invFun p := (biquadTwoHom p.1).coprod (biquadTwoHom p.2)
  left_inv f := by
    apply AddMonoidHom.ext
    rintro ⟨x, y⟩
    change (if x = 0 then 0 else f (1,0)) + (if y = 0 then 0 else f (0,1)) = f (x,y)
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hz : f (0,0) = 0 := map_zero f
    have hp : f 1 = f (1,0) + f (0,1) := by
      exact (congrArg f (show (1,1) = ((1,0) : BiquadFour) + (0,1) by decide)).trans
        (map_add f _ _)
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [hz, hp]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (if (1 : ZMod 2) = 0 then 0 else p.1.val) +
        (if (0 : ZMod 2) = 0 then 0 else p.2.val) = p.1.val
      simp
    · apply Subtype.ext
      change (if (0 : ZMod 2) = 0 then 0 else p.1.val) +
        (if (1 : ZMod 2) = 0 then 0 else p.2.val) = p.2.val
      simp

theorem biquad_invariant_card (A : Type*) [AddCommGroup A] :
    Nat.card {f : BiquadFour → A // BiquadInvariant f} =
      Nat.card {a : A // a + a = 0} ^ 2 := by
  rw [Nat.card_congr (biquadInvariantEquiv BiquadFour A),
    Nat.card_congr (biquadHomEquiv A), Nat.card_prod, pow_two]

theorem biquad_invariant_four (h : Nat.card {a : A // a + a = 0} = 2) :
    Nat.card {f : BiquadFour → A // BiquadInvariant f} = 4 := by
  exact (biquad_invariant_card A).trans ((congrArg (fun n : ℕ => n ^ 2) h).trans (by decide))

theorem biquad_invariant_zero [IsAddTorsionFree A] {f : BiquadFour → A}
    (hf : BiquadInvariant f) : f = 0 := by
  funext x
  change f x = 0
  apply nsmul_right_injective (show (2 : ℕ) ≠ 0 by decide)
  change (2 : ℕ) • f x = (2 : ℕ) • (0 : A)
  rw [two_nsmul, two_nsmul, zero_add]
  exact biquad_hom_double (biquadInvariantEquiv BiquadFour A ⟨f, hf⟩) x

end Manin
