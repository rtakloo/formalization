import Manin.BiquadHTwoRestrict
import Manin.BiquadInflate
import Mathlib.Algebra.NoZeroSMulDivisors.Pi

/-! Example 9.3. Continuous local splitting of the inflated integral
two-cocycle detects the same classes as restriction to the image subgroup.
The cocycle is written in coordinates normalized at zero. -/
namespace Manin

noncomputable def biquadTranslate (g : Multiplicative BiquadFour) :
    (BiquadFour → ℤ) →+ (BiquadFour → ℤ) where
  toFun f x := f (x+g.toAdd) - f g.toAdd
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp only [Pi.add_apply]; abel

variable {P : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]

def BiquadLocalSplit (q : P →* Multiplicative BiquadFour) (c : BiquadIntegralTwo) : Prop :=
  ∃ f : P → BiquadFour → ℤ, IsLocallyConstant f ∧ f 1 = 0 ∧ (∀ g, f g 0 = 0) ∧
    ∀ g h, c.val (q g).toAdd (q h).toAdd =
      f g + biquadTranslate (q g) (f h) - f (g*h)

theorem biquad_local_split_iff (q : P →* Multiplicative BiquadFour)
    (hq : IsLocallyConstant q) (C : AddSubgroup BiquadFour)
    (hC : ∀ t, t ∈ C ↔ ∃ g, (q g).toAdd = t) (c : BiquadIntegralTwo) :
    BiquadLocalSplit q c ↔ BiquadIntegralBoundary C c.val := by
  constructor
  · rintro ⟨f,hf,h1,h0,hδ⟩
    have hs : ∀ t : BiquadFour, ∃ g : P, t ∈ C → (q g).toAdd = t := by
      intro t
      by_cases ht : t ∈ C
      · obtain ⟨g,hg⟩ := (hC t).mp ht
        exact ⟨g,fun _ => hg⟩
      · exact ⟨1,fun h => (ht h).elim⟩
    choose s hs using hs
    let i := fun t => f (s t)
    have hi (g : P) : f g = i (q g).toAdd := by
      apply biquad_inflation_fiber q biquadTranslate hf
        (c := fun a b => c.val a.toAdd b.toAdd) hδ
      exact (hs _ ((hC _).mpr ⟨g,rfl⟩)).symm
    have hi0 := hi 1
    rw [h1,map_one] at hi0
    refine ⟨i,fun x => congrFun hi0.symm x,fun t => h0 (s t),?_⟩
    intro t ht u hu x
    obtain ⟨g,rfl⟩ := (hC t).mp ht
    obtain ⟨h,rfl⟩ := (hC u).mp hu
    have he := hδ g h
    rw [hi g,hi h,hi (g*h),map_mul] at he
    exact congrFun he x
  · rintro ⟨i,h1,h0,hi⟩
    refine ⟨fun g => i (q g).toAdd,hq.comp (fun a => i a.toAdd),?_,fun g => h0 _,?_⟩
    · simp only [map_one]
      exact funext h1
    · intro g h
      simp only [map_mul]
      exact funext (hi _ ((hC _).mpr ⟨g,rfl⟩) _ ((hC _).mpr ⟨h,rfl⟩))

variable {I : Type*} {L : I → Type*} [∀ i, Group (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, CompactSpace (L i)]

theorem biquad_localization_iff (q : ∀ i, L i →* Multiplicative BiquadFour)
    (hq : ∀ i, IsLocallyConstant (q i)) (C : I → AddSubgroup BiquadFour)
    (hC : ∀ i t, t ∈ C i ↔ ∃ g, (q i g).toAdd = t) (c : BiquadIntegralTwo) :
    (∀ i, BiquadLocalSplit (q i) c) ↔ biquadTwoClass c ∈ biquadLocalKernel C := by
  rw [biquad_h_two_local_iff]
  exact forall_congr' fun i => biquad_local_split_iff (q i) (hq i) (C i) (hC i) c

end Manin
