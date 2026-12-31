import Manin.BiquadHTwo
import Manin.BiquadKernel

/-! Example 9.3. Restriction of the degree-two integral classes to
decomposition subgroups, computed via the dimension shift. -/

namespace Manin
open scoped Classical

theorem biquad_h_two_restrict (c : BiquadIntegralTwo) (C : AddSubgroup BiquadFour) :
    BiquadIntegralBoundary C c.val ↔
      ∃ b : BiquadFour → BiquadCircle, b 0 = 0 ∧
        ∀ t ∈ C, ∀ x, (biquadTwoReduction c).val t x = b (x+t) - b t - b x := by
  constructor
  · intro hi
    by_cases hC : C = ⊤
    · subst C
      obtain ⟨b,hb,h⟩ := biquad_two_principal_of_boundary (biquad_two_average_zero c)
        (biquad_two_average_normal c) (biquad_two_average c) hi
      exact ⟨b,hb,fun t _ x => h t x⟩
    · exact biquad_proper_split (biquadTwoReduction c).property biquad_half hC
  · exact biquad_two_boundary_of_principal (biquad_two_average_zero c)
      (biquad_two_average_normal c) (biquad_two_average c)

variable {I : Type*} (C : I → AddSubgroup BiquadFour)

theorem biquad_h_two_local_iff (c : BiquadIntegralTwo) :
    biquadTwoClass c ∈ biquadLocalKernel C ↔
      ∀ i, BiquadIntegralBoundary (C i) c.val := by
  constructor
  · rintro ⟨f,he,hf⟩ i
    obtain ⟨a,ha,he⟩ := (show ∃ a : BiquadFour → BiquadCircle, a 0 = 0 ∧ ∀ t x,
      f.val t x - (biquadTwoReduction c).val t x = (a (x+t) - a t) - a x
      from Quotient.exact (show Quotient.mk biquadClasses f =
        Quotient.mk biquadClasses (biquadTwoReduction c) from he))
    obtain ⟨b,hb,hf⟩ := hf i
    apply (biquad_h_two_restrict c (C i)).mpr
    refine ⟨b-a,by simp [ha,hb],fun t ht x => ?_⟩
    have h := he t x
    rw [hf t ht x] at h
    calc
      _ = (b (x+t) - b t - b x) -
          ((b (x+t) - b t - b x) - (biquadTwoReduction c).val t x) := by abel
      _ = _ := by rw [h]; simp only [Pi.sub_apply]; abel
  · intro h
    exact ⟨biquadTwoReduction c,rfl,fun i => (biquad_h_two_restrict c (C i)).mp (h i)⟩

def biquadHTwoLocalKernel : Set (Quotient biquadHTwoClasses) :=
  {q | ∃ c : BiquadIntegralTwo, Quotient.mk biquadHTwoClasses c = q ∧
    ∀ i, BiquadIntegralBoundary (C i) c.val}

theorem biquad_h_two_kernel_iff (q : Quotient biquadHTwoClasses) :
    q ∈ biquadHTwoLocalKernel C ↔ biquadHTwoEquiv q ∈ biquadLocalKernel C := by
  constructor
  · rintro ⟨c,rfl,h⟩
    exact (biquad_h_two_local_iff C c).mpr h
  · refine Quotient.inductionOn q fun c h => ?_
    exact ⟨c,rfl,(biquad_h_two_local_iff C c).mp h⟩

theorem biquad_h_two_kernel_card :
    Nat.card (biquadHTwoLocalKernel C) = if ∃ i, C i = ⊤ then 1 else 2 := by
  let e : biquadHTwoLocalKernel C ≃ biquadLocalKernel C :=
    biquadHTwoEquiv.subtypeEquiv (biquad_h_two_kernel_iff C)
  exact (Nat.card_congr e).trans (biquad_kernel_card C)

end Manin
