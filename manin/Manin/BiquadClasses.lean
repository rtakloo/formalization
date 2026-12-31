import Manin.BiquadCocycle
import Mathlib.Data.ZMod.Basic

/-! Example 9.3. Explicit representatives for the central extension
classes on the Klein four group. Use an arbitrary divisible abelian
coefficient group, with trivial action. -/
namespace Manin

abbrev BiquadFour := ZMod 2 × ZMod 2

variable {A : Type*} [AddCommGroup A]

noncomputable def biquadCross (t : A) (x y : BiquadFour) : A :=
  if x.1 = 0 ∨ y.2 = 0 then 0 else t

theorem biquad_cross_add (t : A) (ht : t+t = 0) (x y z : BiquadFour) :
    biquadCross t (x+y) z = biquadCross t x z + biquadCross t y z ∧
    biquadCross t x (y+z) = biquadCross t x y + biquadCross t x z := by
  have h (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  constructor
  · rcases h x.1 with hx|hx <;> rcases h y.1 with hy|hy <;>
      rcases h z.2 with hz|hz <;>
      simp [biquadCross,hx,hy,hz,show (1 : ZMod 2)+1=0 by decide,ht]
  · rcases h x.1 with hx|hx <;> rcases h y.2 with hy|hy <;>
      rcases h z.2 with hz|hz <;>
      simp [biquadCross,hx,hy,hz,show (1 : ZMod 2)+1=0 by decide,ht]

theorem biquad_cross_cocycle (t : A) (ht : t+t = 0) :
    BiquadCocycle (biquadCross t) ∧
      biquadCross t (1,0) (0,1) - biquadCross t (0,1) (1,0) = t := by
  refine ⟨⟨fun x => by simp [biquadCross],fun x => by simp [biquadCross],?_⟩,
    by simp [biquadCross]⟩
  intro x y z
  rw [(biquad_cross_add t ht x y z).1,(biquad_cross_add t ht x y z).2]
  abel

theorem biquad_cocycle_classes {c d : BiquadFour → BiquadFour → A}
    (hc : BiquadCocycle c) (hd : BiquadCocycle d) (half : ∀ z : A, ∃ u, u+u = z) :
    c (1,0) (0,1) - c (0,1) (1,0) = d (1,0) (0,1) - d (0,1) (1,0) ↔
    ∃ f : BiquadFour → A, ∀ x y, c x y - d x y = f x + f y - f (x+y) := by
  have h : BiquadCocycle (fun x y => c x y - d x y) := by
    refine ⟨fun x => by simp only [hc.1,hd.1,sub_self],fun x => by simp only [hc.2.1,hd.2.1,sub_self],?_⟩
    intro x y z
    dsimp only
    rw [sub_add_sub_comm, hc.2.2,hd.2.2,sub_add_sub_comm]
  have hgen : ∀ x : BiquadFour, x = 0 ∨ x = (1,0) ∨ x = (0,1) ∨ x = (1,0)+(0,1) := by decide
  refine Iff.trans ?_ (biquad_cocycle_split h (a := (1,0)) (b := (0,1))
    (by decide) (by decide) (by decide) (by decide) (by decide) hgen half)
  dsimp only
  rw [sub_eq_sub_iff_add_eq_add,sub_eq_sub_iff_add_eq_add,add_comm (d (1,0) (0,1))]

end Manin
