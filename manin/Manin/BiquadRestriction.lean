import Manin.BiquadGalois

/-! Example 9.3. Restrict continuous degree-two classes along a local
Galois homomorphism. For classes inflated from the finite quotient,
vanishing after restriction can be tested in the sign image. -/
namespace Manin
open Multiplicative

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (q : G →* Multiplicative BiquadFour) (r : H →* G) (hr : Continuous r)

noncomputable def biquadZeroTwo : BiquadGaloisTwo q :=
  ⟨fun _ _ => 0, IsLocallyConstant.const _,fun _ => rfl,fun _ => rfl,
    fun _ _ => rfl,fun _ _ _ => by simp⟩

noncomputable def biquadRestrictionTwo (hr : Continuous r) (z : BiquadGaloisTwo q) :
    BiquadGaloisTwo (q.comp r) := by
  refine ⟨fun g h => z.val (r g) (r h),?_,?_,?_,fun g h => z.property.2.2.2.1 _ _,?_⟩
  · exact z.property.1.comp_continuous
      ((hr.comp continuous_fst).prodMk (hr.comp continuous_snd))
  · intro h
    simp only [map_one,z.property.2.1]
  · intro g
    simp only [map_one,z.property.2.2.1]
  · intro g h k
    simp only [map_mul]
    exact z.property.2.2.2.2 (r g) (r h) (r k)

noncomputable def biquadRestriction (hr : Continuous r) :
    Quotient (biquadGaloisClasses q) → Quotient (biquadGaloisClasses (q.comp r)) := by
  refine Quotient.map (biquadRestrictionTwo q r hr) ?_
  rintro z w ⟨b,hb,h1,h0,h⟩
  refine ⟨b ∘ r,hb.comp_continuous hr,by simp [h1],fun g => h0 _,?_⟩
  intro g k
  simp only [Function.comp_apply,map_mul]
  exact h (r g) (r k)

theorem biquad_restriction_zero (hq : IsLocallyConstant q) (c : BiquadIntegralTwo) :
    biquadRestriction q r hr (biquadInflation q hq (Quotient.mk biquadHTwoClasses c)) =
      Quotient.mk (biquadGaloisClasses (q.comp r)) (biquadZeroTwo (q.comp r)) ↔
        BiquadLocalSplit (q.comp r) c := by
  change Quotient.mk (biquadGaloisClasses (q.comp r))
    (biquadRestrictionTwo q r hr (biquadInflatedTwo q hq c)) = _ ↔ _
  constructor
  · intro he
    obtain ⟨b,hb,h1,h0,h⟩ := Quotient.exact he
    refine ⟨b,hb,h1,h0,fun g k => ?_⟩
    exact (sub_zero _).symm.trans (h g k)
  · rintro ⟨b,hb,h1,h0,h⟩
    apply Quotient.sound
    exact ⟨b,hb,h1,h0,fun g k => (sub_zero _).trans (h g k)⟩

variable {I : Type*} {L : I → Type*} [∀ i, Group (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, CompactSpace (L i)]

theorem biquad_restriction_iff (hq : IsLocallyConstant q) (p : ∀ i, L i →* G)
    (hp : ∀ i, Continuous (p i)) (C : I → AddSubgroup BiquadFour)
    (hC : ∀ i t, t ∈ C i ↔ ∃ g, (q (p i g)).toAdd = t)
    (a : Quotient biquadHTwoClasses) :
    (∀ i, biquadRestriction q (p i) (hp i) (biquadInflation q hq a) =
      Quotient.mk (biquadGaloisClasses (q.comp (p i))) (biquadZeroTwo (q.comp (p i)))) ↔
        a ∈ biquadHTwoLocalKernel C := by
  refine Quotient.inductionOn a fun c => ?_
  rw [biquad_h_two_kernel_iff,biquad_h_two_apply]
  exact (forall_congr' fun i => biquad_restriction_zero q (p i) (hp i) hq c).trans
    (biquad_localization_iff (fun i => q.comp (p i)) (fun i => hq.comp_continuous (hp i)) C hC c)

end Manin
