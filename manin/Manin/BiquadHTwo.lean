import Manin.BiquadHTwoLift

/-! Example 9.3. Rational averaging realizes the dimension shift
between integral two-cocycles modulo integral coboundaries and
circle-valued crossed maps modulo principal crossed maps. -/

namespace Manin

theorem biquad_h_two_test {c : BiquadFour → BiquadFour → BiquadFour → ℤ}
    {z : BiquadFour → BiquadFour → ℚ} {f g : BiquadCrossed}
    (hz : ∀ x, z 0 x = 0) (hn : ∀ t, z t 0 = 0)
    (hd : ∀ t u x, biquadDelta z t u x = (c t u x : ℚ))
    (hr : ∀ t x, (z t x : BiquadCircle) = f.val t x - g.val t x) :
    Quotient.mk biquadClasses f = Quotient.mk biquadClasses g ↔
      BiquadIntegralBoundary ⊤ c := by
  constructor
  · intro he
    obtain ⟨b,hb,he⟩ := (show ∃ b : BiquadFour → BiquadCircle, b 0 = 0 ∧ ∀ t x,
      f.val t x - g.val t x = (b (x+t) - b t) - b x from Quotient.exact he)
    exact biquad_two_boundary_of_principal hz hn hd ⟨b,hb,fun t _ x =>
      (hr t x).trans (he t x)⟩
  · intro hi
    obtain ⟨b,hb,h⟩ := biquad_two_principal_of_boundary hz hn hd hi
    apply Quotient.sound
    exact ⟨b,hb,fun t x => (hr t x).symm.trans (h t x)⟩

noncomputable def biquadTwoClass (c : BiquadIntegralTwo) : Quotient biquadClasses :=
  Quotient.mk biquadClasses (biquadTwoReduction c)

theorem biquad_h_two_iff (c d : BiquadIntegralTwo) :
    biquadTwoClass c = biquadTwoClass d ↔ BiquadIntegralBoundary ⊤ (c.val-d.val) := by
  apply biquad_h_two_test (z := biquadTwoAverage c - biquadTwoAverage d)
    (f := biquadTwoReduction c) (g := biquadTwoReduction d)
  · simp [biquad_two_average_zero]
  · simp [biquad_two_average_normal]
  · intro t u x
    simp only [biquad_delta_sub,biquad_two_average,Pi.sub_apply,Int.cast_sub]
  · intro t x
    rfl

theorem biquad_h_two_surjective : Function.Surjective biquadTwoClass := by
  intro q
  refine Quotient.inductionOn q fun f => ?_
  obtain ⟨c,z,hz,hn,hd,hr⟩ := biquad_two_lift f
  refine ⟨c,?_⟩
  refine (biquad_h_two_test (c := fun _ _ _ => 0) (z := biquadTwoAverage c-z)
    (f := biquadTwoReduction c) (g := f) ?_ ?_ ?_ ?_).mpr ?_
  · simp [hz,biquad_two_average_zero]
  · simp [hn,biquad_two_average_normal]
  · intro t u x
    rw [biquad_delta_sub,biquad_two_average,hd,sub_self,Int.cast_zero]
  · intro t x
    exact congrArg (fun r : BiquadCircle => (biquadTwoAverage c t x : BiquadCircle) - r)
      (hr t x)
  · exact ⟨fun _ _ => 0,fun _ => rfl,fun _ => rfl,fun _ _ _ _ _ => by simp [biquadDelta]⟩

noncomputable def biquadHTwoClasses : Setoid BiquadIntegralTwo :=
  Setoid.ker biquadTwoClass

theorem biquad_h_two_classes (c d : BiquadIntegralTwo) :
    biquadHTwoClasses.r c d ↔ BiquadIntegralBoundary ⊤ (c.val-d.val) :=
  biquad_h_two_iff c d

noncomputable def biquadHTwoEquiv : Quotient biquadHTwoClasses ≃ Quotient biquadClasses :=
  Setoid.quotientKerEquivOfSurjective biquadTwoClass biquad_h_two_surjective

theorem biquad_h_two_apply (c : BiquadIntegralTwo) :
    biquadHTwoEquiv (Quotient.mk biquadHTwoClasses c) = biquadTwoClass c := rfl

theorem biquad_h_two_two : Nat.card (Quotient biquadHTwoClasses) = 2 :=
  (Nat.card_congr biquadHTwoEquiv).trans biquad_classes_two

end Manin
