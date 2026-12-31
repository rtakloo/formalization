import Manin.BiquadContinuous
import Manin.BiquadGalois

/-! Example 9.3. The kernel of continuous pullback to the boundary
permutation lattice is precisely the inflation of the degree-two
classes on the finite quotient. -/
namespace Manin
open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (q : G →* Multiplicative BiquadFour) (hq : IsLocallyConstant q)
    (hs : Function.Surjective q)

include hs in
theorem biquad_inflation_inj : Function.Injective (biquadInflation q hq) := by
  intro a b
  refine Quotient.inductionOn₂ a b fun c d h => ?_
  have hcd : (biquadGaloisClasses q).r (biquadInflatedTwo q hq c) (biquadInflatedTwo q hq d) :=
    Quotient.exact h
  obtain ⟨f,hf,h1,h0,hδ⟩ := hcd
  obtain ⟨u,hu,he⟩ := biquad_inflation_descend q hs biquadTranslate
    (c := fun g k => c.val g.toAdd k.toAdd - d.val g.toAdd k.toAdd) hf hδ
  apply Quotient.sound
  apply (biquad_h_two_classes c d).mpr
  refine ⟨fun t => u (ofAdd t),?_,?_,fun g _ k _ => congrFun (he (ofAdd g) (ofAdd k))⟩
  · have hz := hu 1
    rw [h1,map_one] at hz
    exact congrFun hz.symm
  · intro g
    obtain ⟨x,hx⟩ := hs (ofAdd g)
    change u (ofAdd g) 0 = 0
    rw [← hx,← hu,h0]

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    [NoZeroSMulDivisors ℤ P] (D : BiquadSequence S P)

include hs in
theorem biquad_inflation_range :
    Set.range (biquadInflation q hq) = biquadGaloisKernel q D := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact biquad_inflation_mem q hq D b
  · rintro ⟨z,rfl,hi⟩
    obtain ⟨c,hc⟩ := biquad_continuous_split D q hq hs z.property.2.2.2.1 hi
    refine ⟨Quotient.mk biquadHTwoClasses c,Eq.symm ?_⟩
    change Quotient.mk (biquadGaloisClasses q) z =
      Quotient.mk (biquadGaloisClasses q) (biquadInflatedTwo q hq c)
    exact Quotient.sound hc

noncomputable def biquadGlobalEquiv :
    Quotient biquadHTwoClasses ≃ biquadGaloisKernel q D :=
  (Equiv.ofInjective (biquadInflation q hq) (biquad_inflation_inj q hq hs)).trans
    (Equiv.setCongr (biquad_inflation_range q hq hs D))

theorem biquad_global_equiv_apply (a : Quotient biquadHTwoClasses) :
    (biquadGlobalEquiv q hq hs D a).val = biquadInflation q hq a := rfl

include hs hq in
theorem biquad_global_kernel_two : Nat.card (biquadGaloisKernel q D) = 2 :=
  (Nat.card_congr (biquadGlobalEquiv q hq hs D)).symm.trans biquad_h_two_two

end Manin
