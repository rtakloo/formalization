import Manin.BiquadOrder
import Manin.BiquadRestrict

/-! Example 9.3. The simultaneous kernel in the shifted cohomology
model has order one or two according as a decomposition group is
full or all are proper. -/
namespace Manin
open Set
open scoped Classical

noncomputable def biquadZero : BiquadCrossed :=
  ⟨fun _ _ => 0,fun _ => rfl,fun _ => rfl,fun _ _ _ => by simp⟩

variable {I : Type*} (C : I → AddSubgroup BiquadFour)

def biquadLocalKernel : Set (Quotient biquadClasses) :=
  {q | ∃ f : BiquadCrossed, Quotient.mk biquadClasses f = q ∧
    ∀ i, ∃ b : BiquadFour → BiquadCircle, b 0 = 0 ∧
      ∀ t ∈ C i, ∀ x, f.val t x = b (x+t) - b t - b x}

theorem biquad_kernel_of_full (h : ∃ i, C i = ⊤) :
    biquadLocalKernel C = {Quotient.mk biquadClasses biquadZero} := by
  obtain ⟨i,hi⟩ := h
  ext q
  constructor
  · rintro ⟨f,rfl,hf⟩
    obtain ⟨b,hb,h⟩ := hf i
    apply Quotient.sound
    refine ⟨b,hb,fun t x => ?_⟩
    change f.val t x - 0 = _
    rw [sub_zero]
    exact h t (by rw [hi]; exact AddSubgroup.mem_top _) x
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact ⟨biquadZero,rfl,fun _ => ⟨fun _ => 0,rfl,fun _ _ _ => by simp [biquadZero]⟩⟩

theorem biquad_kernel_of_proper (h : ∀ i, C i ≠ ⊤) :
    biquadLocalKernel C = univ := by
  apply eq_univ_of_forall
  intro q
  refine Quotient.inductionOn q fun f => ?_
  exact ⟨f,rfl,fun i => biquad_proper_split f.property biquad_half (h i)⟩

theorem biquad_kernel_card :
    Nat.card (biquadLocalKernel C) = if ∃ i, C i = ⊤ then 1 else 2 := by
  classical
  split
  · rename_i h
    rw [biquad_kernel_of_full C h]
    exact Nat.card_unique
  · rename_i h
    rw [biquad_kernel_of_proper C (not_exists.mp h),Nat.card_congr (Equiv.Set.univ _)]
    exact biquad_classes_two

end Manin
