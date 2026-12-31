import Manin.BiquadHOneLift
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.Choose

/-! Example 9.3. A rational primitive of an integral crossed
homomorphism reduces to a fixed class modulo ℤ. Conversely, lift
a fixed class to ℚ and take its integral coboundary. -/
namespace Manin

abbrev BiquadIntegralCrossed := {f : BiquadFour → BiquadFour → ℤ // BiquadShift f}

noncomputable def biquadPrimitive (f : BiquadIntegralCrossed) : BiquadFour → ℚ :=
  biquadAverage (fun g x => (f.val g x : ℚ))

theorem biquad_primitive_spec (f : BiquadIntegralCrossed) :
    biquadPrimitive f 0 = 0 ∧ ∀ t x, (f.val t x : ℚ) =
      (biquadPrimitive f (x+t) - biquadPrimitive f t) - biquadPrimitive f x := by
  have hf : BiquadShift (fun g x => (f.val g x : ℚ)) := by
    refine ⟨fun x => ?_,fun g => ?_,fun g h x => ?_⟩
    · simp [f.property.1]
    · simp [f.property.2.1]
    · simp only [f.property.2.2,Int.cast_add,Int.cast_sub]
  exact biquad_average_spec hf

noncomputable def biquadHOneMap (f : BiquadIntegralCrossed) :
    {t : BiquadFour → BiquadCircle // BiquadInvariant t} := by
  refine ⟨fun x => (biquadPrimitive f x : BiquadCircle),?_,fun g x => ?_⟩
  · simp only [(biquad_primitive_spec f).1,AddCircle.coe_zero]
  · apply sub_eq_zero.mp
    change (((biquadPrimitive f (x+g) - biquadPrimitive f g) -
      biquadPrimitive f x : ℚ) : BiquadCircle) = 0
    exact (biquad_integral_iff _).mpr ⟨f.val g x,(biquad_primitive_spec f).2 g x⟩

theorem biquad_h_one_iff (f g : BiquadIntegralCrossed) :
    biquadHOneMap f = biquadHOneMap g ↔
    ∃ b : BiquadFour → ℤ, b 0 = 0 ∧ ∀ t x,
      f.val t x - g.val t x = (b (x+t) - b t) - b x := by
  obtain ⟨hf0,hf⟩ := biquad_primitive_spec f
  obtain ⟨hg0,hg⟩ := biquad_primitive_spec g
  let B (x : BiquadFour) := biquadPrimitive f x - biquadPrimitive g x
  have hB0 : B 0 = 0 := by simp [B,hf0,hg0]
  have hB (t x : BiquadFour) :
      ((f.val t x - g.val t x : ℤ) : ℚ) = (B (x+t) - B t) - B x := by
    rw [Int.cast_sub,hf,hg]
    unfold B
    abel
  have hc (x : BiquadFour) : (B x : BiquadCircle) =
      (biquadHOneMap f).val x - (biquadHOneMap g).val x := rfl
  constructor
  · intro he
    have hi (x : BiquadFour) : ∃ a : ℤ, (a : ℚ) = B x := by
      apply (biquad_integral_iff _).mp
      rw [hc,he,sub_self]
    choose b hb using hi
    refine ⟨b,Int.cast_injective (α := ℚ) ?_,fun t x => Int.cast_injective (α := ℚ) ?_⟩
    · rw [hb,hB0,Int.cast_zero]
    · rw [hB,Int.cast_sub,Int.cast_sub,hb,hb,hb]
  · rintro ⟨b,hb0,hb⟩
    have he : B = fun x => (b x : ℚ) := by
      apply biquad_rational_unique (c := fun x => (b x : ℚ)) hB0 (by simp [hb0])
      intro t x
      rw [← hB,hb,Int.cast_sub,Int.cast_sub]
    apply Subtype.ext
    funext x
    apply sub_eq_zero.mp
    rw [← hc]
    exact (biquad_integral_iff _).mpr ⟨b x,(congrFun he x).symm⟩

theorem biquad_h_one_surjective : Function.Surjective biquadHOneMap := by
  intro t
  have hl (x : BiquadFour) := biquad_circle_lift (t.val x)
  choose b hb hb0 using hl
  have hz : b 0 = 0 := hb0 0 t.property.1
  have hi (g x : BiquadFour) : ∃ a : ℤ, (a : ℚ) = (b (x+g) - b g) - b x := by
    apply (biquad_integral_iff _).mp
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hb,hb,hb,t.property.2,sub_self]
  choose f hf using hi
  have hshift : BiquadShift f := by
    refine ⟨fun x => Int.cast_injective (α := ℚ) ?_,
      fun g => Int.cast_injective (α := ℚ) ?_,
      fun g h x => Int.cast_injective (α := ℚ) ?_⟩
    · simp [hf,hz]
    · simp [hf,hz]
    · simp only [Int.cast_add,Int.cast_sub,hf,add_assoc]
      abel
  let F : BiquadIntegralCrossed := ⟨f,hshift⟩
  have he : biquadPrimitive F = b := by
    apply biquad_rational_unique (biquad_primitive_spec F).1 hz
    exact fun g x => ((biquad_primitive_spec F).2 g x).symm.trans (hf g x)
  refine ⟨F,Subtype.ext ?_⟩
  funext x
  change (biquadPrimitive F x : BiquadCircle) = t.val x
  rw [he,hb]

noncomputable def biquadIntegralClasses : Setoid BiquadIntegralCrossed where
  r f g := ∃ b : BiquadFour → ℤ, b 0 = 0 ∧ ∀ t x,
    f.val t x - g.val t x = (b (x+t) - b t) - b x
  iseqv := by
    constructor
    · exact fun f => (biquad_h_one_iff f f).mp rfl
    · exact fun {f g} h => (biquad_h_one_iff g f).mp ((biquad_h_one_iff f g).mpr h).symm
    · exact fun {f g k} h h' => (biquad_h_one_iff f k).mp
        (((biquad_h_one_iff f g).mpr h).trans ((biquad_h_one_iff g k).mpr h'))

noncomputable def biquadHOneEquiv : Quotient biquadIntegralClasses ≃
    {t : BiquadFour → BiquadCircle // BiquadInvariant t} := by
  refine Equiv.trans ?_ (Setoid.quotientKerEquivOfSurjective biquadHOneMap
    biquad_h_one_surjective)
  exact Quotient.congrRight (fun f g => (biquad_h_one_iff f g).symm)

theorem biquad_h_one_four : Nat.card (Quotient biquadIntegralClasses) = 4 :=
  (Nat.card_congr biquadHOneEquiv).trans (biquad_invariant_four biquad_circle_two)

end Manin
