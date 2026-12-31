import Manin.BiquadShift
import Manin.BiquadCircle
import Mathlib.Data.Setoid.Basic

/-! Example 9.3. Count the classes of the shifted module using the
commutator. Equality of the invariant is exactly the coboundary relation. -/
namespace Manin

abbrev BiquadCrossed := {f : BiquadFour → BiquadFour → BiquadCircle // BiquadShift f}

noncomputable def biquadDetect (f : BiquadCrossed) :
    {t : BiquadCircle // t + t = 0} :=
  ⟨f.val (0,1) (1,0) - f.val (1,0) (0,1),
    biquad_cocycle_double ((biquad_shift_iff _).mp f.property)
      (a := (1,0)) (by decide) (0,1)⟩

theorem biquad_detect_iff (f g : BiquadCrossed) :
    biquadDetect f = biquadDetect g ↔
    ∃ b : BiquadFour → BiquadCircle, b 0 = 0 ∧ ∀ t x,
      f.val t x - g.val t x = (b (x+t) - b t) - b x := by
  rw [Subtype.ext_iff]
  exact biquad_shift_classes f.property g.property biquad_half

theorem biquad_detect_surjective : Function.Surjective biquadDetect := by
  rintro ⟨t,ht⟩
  obtain ⟨hc,he⟩ := biquad_cross_cocycle t ht
  let f := fun g x => biquadCross t x g
  have hf : BiquadShift f := (biquad_shift_iff _).mpr hc
  exact ⟨⟨f,hf⟩,Subtype.ext he⟩

noncomputable def biquadClasses : Setoid BiquadCrossed where
  r f g := ∃ b : BiquadFour → BiquadCircle, b 0 = 0 ∧ ∀ t x,
    f.val t x - g.val t x = (b (x+t) - b t) - b x
  iseqv := by
    constructor
    · exact fun f => (biquad_detect_iff f f).mp rfl
    · exact fun {f g} h => (biquad_detect_iff g f).mp ((biquad_detect_iff f g).mpr h).symm
    · exact fun {f g k} h h' => (biquad_detect_iff f k).mp
        (((biquad_detect_iff f g).mpr h).trans ((biquad_detect_iff g k).mpr h'))

theorem biquad_classes_two : Nat.card (Quotient biquadClasses) = 2 := by
  have he : biquadClasses = Setoid.ker biquadDetect :=
    Setoid.ext fun f g => (biquad_detect_iff f g).symm
  rw [he,Nat.card_congr (Setoid.quotientKerEquivOfSurjective biquadDetect
    biquad_detect_surjective),biquad_circle_two]

end Manin
