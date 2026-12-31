import Manin.BiquadHTwoCocycle
import Manin.BiquadHOneLift
import Manin.BiquadOrder

/-! Example 9.3. Change of coefficient ring for normalized cochains.
A rational primitive reduces modulo the integers to a crossed map.
The test for splitting on a subgroup uses the same primitive. -/
namespace Manin

def BiquadIntegralBoundary (C : AddSubgroup BiquadFour)
    (c : BiquadFour → BiquadFour → BiquadFour → ℤ) : Prop :=
  ∃ i : BiquadFour → BiquadFour → ℤ, (∀ x, i 0 x = 0) ∧ (∀ g, i g 0 = 0) ∧
    ∀ g ∈ C, ∀ h ∈ C, ∀ x, c g h x = biquadDelta i g h x

theorem biquad_delta_cast (i : BiquadFour → BiquadFour → ℤ) (g h x : BiquadFour) :
    biquadDelta (fun t y => (i t y : ℚ)) g h x = ((biquadDelta i g h x : ℤ) : ℚ) := by
  simp only [biquadDelta,Int.cast_add,Int.cast_sub]

theorem biquad_delta_reduce (z : BiquadFour → BiquadFour → ℚ) (g h x : BiquadFour) :
    biquadDelta (fun t y => (z t y : BiquadCircle)) g h x =
      ((biquadDelta z g h x : ℚ) : BiquadCircle) := by
  simp only [biquadDelta,AddCircle.coe_sub,AddCircle.coe_add]

theorem biquad_shift_delta_iff {A : Type*} [AddCommGroup A] {f : BiquadFour → BiquadFour → A}
    (hz : ∀ x, f 0 x = 0) (hn : ∀ g, f g 0 = 0) :
    BiquadShift f ↔ ∀ g h x, biquadDelta f g h x = 0 := by
  constructor
  · intro hf g h x
    exact sub_eq_zero.mpr (hf.2.2 g h x).symm
  · intro hd
    exact ⟨hz,hn,fun g h x => (sub_eq_zero.mp (hd g h x)).symm⟩

theorem biquad_two_reduction (c : BiquadIntegralTwo) :
    BiquadShift (fun g x => (biquadTwoAverage c g x : BiquadCircle)) := by
  apply (biquad_shift_delta_iff (f := fun g x => (biquadTwoAverage c g x : BiquadCircle))
    (by simp [biquad_two_average_zero,AddCircle.coe_zero])
    (by simp [biquad_two_average_normal,AddCircle.coe_zero])).mpr
  intro g h x
  rw [biquad_delta_reduce,biquad_two_average]
  exact (biquad_integral_iff _).mpr ⟨_,rfl⟩

noncomputable def biquadTwoReduction (c : BiquadIntegralTwo) : BiquadCrossed :=
  ⟨fun g x => (biquadTwoAverage c g x : BiquadCircle),biquad_two_reduction c⟩

theorem biquad_two_lift (f : BiquadCrossed) :
    ∃ (c : BiquadIntegralTwo) (z : BiquadFour → BiquadFour → ℚ),
      (∀ x, z 0 x = 0) ∧ (∀ g, z g 0 = 0) ∧
      (∀ g h x, biquadDelta z g h x = (c.val g h x : ℚ)) ∧
      ∀ g x, (z g x : BiquadCircle) = f.val g x := by
  choose z hr hz using fun g x => biquad_circle_lift (f.val g x)
  have h₀ (x) : z 0 x = 0 := hz 0 x (f.property.1 x)
  have hn (g) : z g 0 = 0 := hz g 0 (f.property.2.1 g)
  have h (g h x) : ∃ n : ℤ, (n : ℚ) = biquadDelta z g h x := by
    apply (biquad_integral_iff _).mp
    rw [← biquad_delta_reduce,show (fun t y => (z t y : BiquadCircle)) = f.val
      from funext fun t => funext fun y => hr t y]
    exact (biquad_shift_delta_iff f.property.1 f.property.2.1).mp f.property g h x
  choose c hc using h
  have ht : BiquadTwo c := by
    apply biquad_two_of_cast
    have he : (fun g h x => (c g h x : ℚ)) = biquadDelta z :=
      funext fun g => funext fun t => funext fun x => hc g t x
    rw [he]
    exact biquad_delta_two h₀ hn
  exact ⟨⟨c,ht⟩,z,h₀,hn,fun g h x => (hc g h x).symm,hr⟩

variable {c : BiquadFour → BiquadFour → BiquadFour → ℤ}
    {z : BiquadFour → BiquadFour → ℚ}

theorem biquad_two_boundary_of_principal {C : AddSubgroup BiquadFour}
    (hz : ∀ x, z 0 x = 0) (hn : ∀ g, z g 0 = 0)
    (hd : ∀ g h x, biquadDelta z g h x = (c g h x : ℚ))
    (hp : ∃ b : BiquadFour → BiquadCircle, b 0 = 0 ∧
      ∀ g ∈ C, ∀ x, (z g x : BiquadCircle) = b (x+g) - b g - b x) :
    BiquadIntegralBoundary C c := by
  classical
  obtain ⟨b,hb,hp⟩ := hp
  choose v hv hv0 using fun x => biquad_circle_lift (b x)
  have h0 := hv0 0 hb
  let u := fun g x : BiquadFour => v (x+g) - v g - v x
  have hi (g x : BiquadFour) : ∃ n : ℤ, (n : ℚ) =
      if g ∈ C then z g x - u g x else 0 := by
    split
    · rename_i hg
      apply (biquad_integral_iff _).mp
      simp only [u,AddCircle.coe_sub,hv,hp g hg,sub_self]
    · exact ⟨0,Int.cast_zero⟩
  choose i hi using hi
  have he (g) (hg : g ∈ C) (x) : (i g x : ℚ) = z g x - u g x := by
    rw [hi,if_pos hg]
  refine ⟨i,fun x => ?_,fun g => ?_,fun g hg h hh x => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    simp [hi,u,hz,h0]
  · apply Int.cast_injective (α := ℚ)
    simp [hi,u,hn,h0]
  · apply Int.cast_injective (α := ℚ)
    have hh' : biquadDelta (z-u) g h x = ((biquadDelta i g h x : ℤ) : ℚ) := by
      rw [← biquad_delta_cast]
      simp only [biquadDelta,Pi.sub_apply,he g hg,he h hh,he (g+h) (C.add_mem hg hh)]
    rw [← hh',biquad_delta_sub,hd,show biquadDelta u g h x = 0 from
      biquad_delta_principal v g h x,sub_zero]

theorem biquad_two_principal_of_boundary
    (hz : ∀ x, z 0 x = 0) (hn : ∀ g, z g 0 = 0)
    (hd : ∀ g h x, biquadDelta z g h x = (c g h x : ℚ))
    (hi : BiquadIntegralBoundary ⊤ c) :
    ∃ b : BiquadFour → BiquadCircle, b 0 = 0 ∧
      ∀ g x, (z g x : BiquadCircle) = b (x+g) - b g - b x := by
  obtain ⟨i,hi0,hin,hi⟩ := hi
  let w := fun g x => (i g x : ℚ)
  have hw : BiquadShift (z-w) := by
    apply (biquad_shift_delta_iff (f := z-w) (by simp [w,hz,hi0])
      (by simp [w,hn,hin])).mpr
    intro g h x
    rw [biquad_delta_sub,hd,hi g (AddSubgroup.mem_top _) h (AddSubgroup.mem_top _)]
    exact sub_eq_zero.mpr (biquad_delta_cast i g h x).symm
  obtain ⟨v,hv,hb⟩ := biquad_rational_average hw
  refine ⟨fun x => (v x : BiquadCircle),by simp [hv,AddCircle.coe_zero],fun g x => ?_⟩
  have hzero : (w g x : BiquadCircle) = 0 := (biquad_integral_iff _).mpr ⟨i g x,rfl⟩
  have he := congrArg (fun r : ℚ => (r : BiquadCircle)) (hb g x)
  simpa only [Pi.sub_apply,AddCircle.coe_sub,hzero,sub_zero] using he

end Manin
