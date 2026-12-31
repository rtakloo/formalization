import Mathlib.Algebra.Group.Subgroup.Basic
import Manin.BiquadShift

/-! Example 9.3. A one-cocycle for functions modulo constants splits
on each cyclic subgroup. The primitive is constructed on pairs of
points interchanged by the nonidentity translation. -/
namespace Manin
variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

theorem biquad_pair_primitive {f : V → A} {t : V}
    (h : ∀ x, f x + f (x+t) = 0)
    (r : V → Prop) (hr : ∀ x, r (x+t) ↔ ¬ r x) :
    ∃ b : V → A, b 0 = 0 ∧ ∀ x, b (x+t) - b x = f x := by
  classical
  let c := fun x => if r x then 0 else -f x
  have hc (x) : c (x+t) - c x = f x := by
    by_cases hx : r x
    · have hn : ¬ r (x+t) := fun h' => ((hr x).mp h') hx
      simp only [c,if_neg hn,if_pos hx,sub_zero]
      exact (eq_neg_iff_add_eq_zero.mpr (h x)).symm
    · simp only [c,if_pos ((hr x).mpr hx),if_neg hx,zero_sub,neg_neg]
  exact ⟨fun x => c x - c 0, sub_self _, fun x => by
    rw [sub_sub_sub_cancel_right,hc]⟩

theorem biquad_cyclic_split {f : V → V → A} (hf : BiquadShift f)
    (half : ∀ a : A, ∃ u, u+u = a) {t : V} (ht : t+t = 0)
    (r : V → Prop) (hr : ∀ x, r (x+t) ↔ ¬ r x) :
    ∃ b : V → A, b 0 = 0 ∧ ∀ x, f t x = b (x+t) - b t - b x := by
  obtain ⟨u,hu⟩ := half (f t t)
  have he (x : V) : (f t x-u) + (f t (x+t)-u) = 0 := by
    have h := hf.2.2 t t x
    rw [ht,hf.1,← hu] at h
    calc
      _ = f t x + (f t (x+t) - (u+u)) := by abel
      _ = 0 := h.symm
  obtain ⟨b,h0,hb⟩ := biquad_pair_primitive (f := fun x => f t x-u) he r hr
  have hbt := hb 0
  rw [zero_add,h0,hf.2.1,sub_zero,zero_sub] at hbt
  refine ⟨b,h0,fun x => ?_⟩
  rw [hbt,sub_right_comm,hb]
  abel

theorem biquad_proper_split {f : BiquadFour → BiquadFour → A} (hf : BiquadShift f)
    (half : ∀ a : A, ∃ u, u+u = a) {C : AddSubgroup BiquadFour} (hC : C ≠ ⊤) :
    ∃ b : BiquadFour → A, b 0 = 0 ∧
      ∀ t ∈ C, ∀ x, f t x = b (x+t) - b t - b x := by
  by_cases h : ∃ t ∈ C, t ≠ 0
  · obtain ⟨t,ht,hne⟩ := h
    have hgen : ∀ a b z : BiquadFour, a ≠ 0 → b ≠ 0 → b ≠ a →
        z = 0 ∨ z = a ∨ z = b ∨ z = a+b := by decide
    have hflip : ∀ a : BiquadFour, a ≠ 0 →
        (∀ x : BiquadFour, (x+a).1 = 0 ↔ x.1 ≠ 0) ∨
        (∀ x : BiquadFour, (x+a).2 = 0 ↔ x.2 ≠ 0) := by decide
    have hex : ∃ r : BiquadFour → Prop, ∀ x, r (x+t) ↔ ¬ r x := by
      rcases hflip t hne with h₁|h₂
      · exact ⟨fun x => x.1 = 0,h₁⟩
      · exact ⟨fun x => x.2 = 0,h₂⟩
    obtain ⟨r,hr⟩ := hex
    have ht2 : ∀ a : BiquadFour, a+a = 0 := by decide
    obtain ⟨b,hb,hf'⟩ := biquad_cyclic_split hf half (ht2 t) r hr
    refine ⟨b,hb,fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · simp [hz0,hf.1,hb]
    by_cases hzt : z = t
    · exact hzt.symm ▸ hf'
    exfalso
    apply hC
    apply top_unique
    intro w _
    rcases hgen t z w hne hz0 hzt with rfl|rfl|rfl|rfl
    · exact C.zero_mem
    · exact ht
    · exact hz
    · exact C.add_mem ht hz
  · refine ⟨fun _ => 0,rfl,fun t ht x => ?_⟩
    have he : t = 0 := Classical.byContradiction fun hn => h ⟨t,ht,hn⟩
    simp [he,hf.1]

end Manin
