import Manin.BiquadPicardExact

/-! Example 9.3. The connecting map is a bijection on classes. Its
value can be computed using any normalized boundary lift. -/
namespace Manin

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

noncomputable def biquadPicardTwo (f : BiquadPicardCrossed D) : BiquadIntegralTwo :=
  Classical.choose (biquad_picard_lift D f)

theorem biquad_picard_two_spec (f : BiquadPicardCrossed D) :
    BiquadPicardLifts D f (biquadPicardTwo D f) :=
  Classical.choose_spec (biquad_picard_lift D f)

noncomputable def biquadPicardConnect :
    Quotient (biquadPicardClasses D) → Quotient biquadHTwoClasses :=
  Quotient.lift (fun f => Quotient.mk biquadHTwoClasses (biquadPicardTwo D f))
    (fun f k h => Quotient.sound ((biquad_picard_iff D
      (biquad_picard_two_spec D f) (biquad_picard_two_spec D k)).mp h))

theorem biquad_picard_connect_apply {f : BiquadPicardCrossed D} {c : BiquadIntegralTwo}
    (hf : BiquadPicardLifts D f c) :
    biquadPicardConnect D (Quotient.mk (biquadPicardClasses D) f) =
      Quotient.mk biquadHTwoClasses c := by
  change Quotient.mk biquadHTwoClasses (biquadPicardTwo D f) = _
  exact Quotient.sound ((biquad_picard_iff D (biquad_picard_two_spec D f) hf).mp
    ((biquadPicardClasses D).iseqv.refl f))

theorem biquad_picard_bijective : Function.Bijective (biquadPicardConnect D) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun f k h => ?_
    change Quotient.mk biquadHTwoClasses (biquadPicardTwo D f) =
      Quotient.mk biquadHTwoClasses (biquadPicardTwo D k) at h
    exact Quotient.sound ((biquad_picard_iff D
      (biquad_picard_two_spec D f) (biquad_picard_two_spec D k)).mpr (Quotient.exact h))
  · intro a
    refine Quotient.inductionOn a fun c => ?_
    obtain ⟨f,hf⟩ := biquad_picard_preimage D c
    exact ⟨_,biquad_picard_connect_apply D hf⟩

noncomputable def biquadPicardEquiv :
    Quotient (biquadPicardClasses D) ≃ Quotient biquadHTwoClasses :=
  Equiv.ofBijective (biquadPicardConnect D) (biquad_picard_bijective D)

theorem biquad_picard_apply {f : BiquadPicardCrossed D} {c : BiquadIntegralTwo}
    (hf : BiquadPicardLifts D f c) :
    biquadPicardEquiv D (Quotient.mk (biquadPicardClasses D) f) =
      Quotient.mk biquadHTwoClasses c :=
  biquad_picard_connect_apply D hf

theorem biquad_picard_two : Nat.card (Quotient (biquadPicardClasses D)) = 2 :=
  (Nat.card_congr (biquadPicardEquiv D)).trans biquad_h_two_two

end Manin
