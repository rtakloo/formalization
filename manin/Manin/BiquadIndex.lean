import Manin.BiquadIndexLift

/-! Example 9.3. The fibers of the connecting map are exactly
the cosets of the image of the invariant divisor lattice. -/

namespace Manin
open Multiplicative

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

theorem biquad_index_lift_iff {p q : biquadFixedPicard D} {f h : BiquadIntegralCrossed}
    (hf : BiquadIndexLift D p f) (hh : BiquadIndexLift D q h) :
    Quotient.mk biquadIntegralClasses f = Quotient.mk biquadIntegralClasses h ↔
      p - q ∈ biquadBoundaryImage D := by
  obtain ⟨z,hz,hi⟩ := hf
  obtain ⟨u,hu,hj⟩ := hh
  rw [Quotient.eq]
  constructor
  · rintro ⟨b,hb0,hb⟩
    let a (s : S) := D.L s b
    have ha : D.π a = 0 := (D.zero a).mpr ⟨b,hb0,fun _ => rfl⟩
    refine ⟨z-u-a,?_,fun g s => ?_⟩
    · rw [map_sub,map_sub,hz,hu,ha,sub_zero]
      rfl
    · have he : f.val g - h.val g = (fun x => b (x+g) - b g) - b := funext (hb g)
      have hL := congrArg (D.L s) he
      rw [map_sub,map_sub,D.equiv s g b hb0,hi,hj] at hL
      simp only [Pi.sub_apply,a]
      linarith only [hL]
  · rintro ⟨a,ha,hfix⟩
    have hzua : D.π (z-u-a) = 0 := by
      rw [map_sub,map_sub,hz,hu,ha]
      exact sub_self (p.val-q.val)
    obtain ⟨b,hb0,hb⟩ := (D.zero _).mp hzua
    refine ⟨b,hb0,fun g x => ?_⟩
    have he : f.val g - h.val g = (fun y => b (y+g) - b g) - b := by
      apply D.inj _ _ (by simp [f.property.2.1,h.property.2.1]) (by simp [hb0])
      intro s
      rw [map_sub,map_sub,D.equiv s g b hb0,hi,hj,hb,hb]
      simp only [Pi.sub_apply,hfix]
      abel
    exact congrFun he x

noncomputable def biquadConnecting (p : biquadFixedPicard D) :
    Quotient biquadIntegralClasses :=
  Quotient.mk biquadIntegralClasses (Classical.choose (biquad_index_lift D p))

theorem biquad_connecting_iff (p q : biquadFixedPicard D) :
    biquadConnecting D p = biquadConnecting D q ↔ p - q ∈ biquadBoundaryImage D :=
  biquad_index_lift_iff D (Classical.choose_spec (biquad_index_lift D p))
    (Classical.choose_spec (biquad_index_lift D q))

theorem biquad_connecting_surjective : Function.Surjective (biquadConnecting D) := by
  intro t
  refine Quotient.inductionOn t (fun f => ?_)
  obtain ⟨p,hp⟩ := biquad_index_descend D f
  refine ⟨p,(biquad_index_lift_iff D (Classical.choose_spec (biquad_index_lift D p)) hp).mpr ?_⟩
  rw [sub_self]
  exact (biquadBoundaryImage D).zero_mem

noncomputable def biquadIndexEquiv :
    (biquadFixedPicard D ⧸ biquadBoundaryImage D) ≃ Quotient biquadIntegralClasses := by
  refine Equiv.trans ?_ (Setoid.quotientKerEquivOfSurjective (biquadConnecting D)
    (biquad_connecting_surjective D))
  refine Quotient.congrRight (fun p q => ?_)
  have he : ((p : biquadFixedPicard D ⧸ biquadBoundaryImage D) = q) ↔
      biquadConnecting D p = biquadConnecting D q :=
    QuotientAddGroup.eq_iff_sub_mem.trans (biquad_connecting_iff D p q).symm
  exact Quotient.eq.symm.trans he

theorem biquad_index : (biquadBoundaryImage D).index = 4 :=
  (Nat.card_congr (biquadIndexEquiv D)).trans biquad_h_one_four

end Manin
