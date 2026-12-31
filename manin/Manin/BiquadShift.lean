import Manin.BiquadClasses

/-! Example 9.3. Representatives of functions modulo constants have
a unique normalization at zero. A one-cocycle with values in this
module is exactly a normalized two-cocycle after interchanging indices. -/
namespace Manin

variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

def BiquadShift (f : V → V → A) : Prop :=
  (∀ x, f 0 x = 0) ∧ (∀ g, f g 0 = 0) ∧
  ∀ g h x, f (g+h) x = f g x + (f h (x+g) - f h g)

theorem biquad_shift_iff (f : V → V → A) :
    BiquadShift f ↔ BiquadCocycle (fun x g => f g x) := by
  constructor
  · rintro ⟨h0,h1,h⟩
    refine ⟨h1,h0,fun x g k => ?_⟩
    dsimp only
    rw [h]
    abel
  · rintro ⟨h0,h1,h⟩
    refine ⟨h1,h0,fun g k x => ?_⟩
    have he : f g x + f k (x+g) = f k g + f (g+k) x := h x g k
    calc
      _ = (f k g + f (g+k) x) - f k g := by abel
      _ = _ := by rw [← he]; abel

theorem biquad_shift_classes {f g : BiquadFour → BiquadFour → A}
    (hf : BiquadShift f) (hg : BiquadShift g) (half : ∀ z : A, ∃ u, u+u = z) :
    f (0,1) (1,0) - f (1,0) (0,1) = g (0,1) (1,0) - g (1,0) (0,1) ↔
    ∃ b : BiquadFour → A, b 0 = 0 ∧
      ∀ t x, f t x - g t x = (b (x+t) - b t) - b x := by
  rw [biquad_cocycle_classes ((biquad_shift_iff f).mp hf) ((biquad_shift_iff g).mp hg) half]
  constructor
  · rintro ⟨a,ha⟩
    have h := ha 0 0
    simp [hf.1,hg.1] at h
    refine ⟨fun x => -a x,by simp only [← h,neg_zero],fun t x => ?_⟩
    dsimp only
    rw [ha x t]
    abel
  · rintro ⟨b,_,hb⟩
    refine ⟨fun x => -b x,fun x t => ?_⟩
    dsimp only
    rw [hb]
    abel

end Manin
