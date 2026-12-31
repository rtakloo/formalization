import Manin.BiquadClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Manin.BiquadCircle

/-! Example 9.3. Normalized inhomogeneous two-cocycles for the lattice
of integral functions on V modulo constants. Representatives vanish at
zero, so the action of g sends b to x ↦ b (x+g) - b g. -/
namespace Manin

variable {A : Type*} [AddCommGroup A]

noncomputable def biquadDelta (z : BiquadFour → BiquadFour → A)
    (g h x : BiquadFour) : A :=
  z g x + (z h (x+g) - z h g) - z (g+h) x

def BiquadTwo (c : BiquadFour → BiquadFour → BiquadFour → A) : Prop :=
  (∀ h x, c 0 h x = 0) ∧ (∀ g x, c g 0 x = 0) ∧ (∀ g h, c g h 0 = 0) ∧
    ∀ g h k x, c g h x + c (g+h) k x =
      (c h k (x+g) - c h k g) + c g (h+k) x

abbrev BiquadIntegralTwo :=
  {c : BiquadFour → BiquadFour → BiquadFour → ℤ // BiquadTwo c}

theorem biquad_delta_two {z : BiquadFour → BiquadFour → A}
    (hz : ∀ x, z 0 x = 0) (hn : ∀ g, z g 0 = 0) : BiquadTwo (biquadDelta z) := by
  refine ⟨fun h x => ?_,fun g x => ?_,fun g h => ?_,fun g h k x => ?_⟩
  · simp [biquadDelta,hz,hn]
  · simp [biquadDelta,hz]
  · simp [biquadDelta,hn]
  · simp only [biquadDelta,add_assoc]
    abel

theorem biquad_delta_sub (z w : BiquadFour → BiquadFour → A) (g h x : BiquadFour) :
    biquadDelta (z-w) g h x = biquadDelta z g h x - biquadDelta w g h x := by
  simp only [biquadDelta,Pi.sub_apply]
  abel

theorem biquad_delta_principal (b : BiquadFour → A) (g h x : BiquadFour) :
    biquadDelta (fun t y => (b (y+t) - b t) - b y) g h x = 0 := by
  simp only [biquadDelta,add_assoc]
  abel

theorem biquad_two_of_cast {c : BiquadFour → BiquadFour → BiquadFour → ℤ}
    (hc : BiquadTwo (fun g h x => (c g h x : ℚ))) : BiquadTwo c := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  refine ⟨fun h x => ?_,fun g x => ?_,fun g h => ?_,fun g h k x => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero]
    exact h₁ h x
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero]
    exact h₂ g x
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero]
    exact h₃ g h
  · apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add,Int.cast_sub]
    exact h₄ g h k x

noncomputable def biquadTwoAverage (c : BiquadIntegralTwo) (g x : BiquadFour) : ℚ :=
  (∑ k : BiquadFour, (c.val g k x : ℚ)) / 4

theorem biquad_two_average_zero (c : BiquadIntegralTwo) (x : BiquadFour) :
    biquadTwoAverage c 0 x = 0 := by
  simp [biquadTwoAverage,c.property.1]

theorem biquad_two_average_normal (c : BiquadIntegralTwo) (g : BiquadFour) :
    biquadTwoAverage c g 0 = 0 := by
  simp [biquadTwoAverage,c.property.2.2.1]

theorem biquad_two_average (c : BiquadIntegralTwo) (g h x : BiquadFour) :
    biquadDelta (biquadTwoAverage c) g h x = (c.val g h x : ℚ) := by
  have hp (k : BiquadFour) :
      (c.val g h x : ℚ) + c.val (g+h) k x =
      ((c.val h k (x+g) : ℚ) - c.val h k g) + c.val g (h+k) x := by
    exact_mod_cast c.property.2.2.2 g h k x
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset BiquadFour) = Finset.univ) (fun k _ => hp k)
  have ht : (∑ k : BiquadFour, (c.val g (h+k) x : ℚ)) =
      ∑ k : BiquadFour, (c.val g k x : ℚ) :=
    Fintype.sum_equiv (Equiv.addLeft h) _ _ fun _ => rfl
  have hcard : Fintype.card BiquadFour = 4 := by
    change Fintype.card (ZMod 2 × ZMod 2) = 4
    rw [Fintype.card_prod,ZMod.card]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hcard,nsmul_eq_mul,ht] at hs
  unfold biquadDelta biquadTwoAverage
  norm_num at hs
  linarith only [hs]

end Manin
