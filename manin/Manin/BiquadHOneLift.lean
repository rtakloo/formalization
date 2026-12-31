import Manin.BiquadShift
import Manin.BiquadInvariants
import Manin.BiquadCircle
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Example 9.3. Lifts in the coefficient sequence ℤ → ℚ → ℚ/ℤ,
and a rational primitive for the normalized shift action. -/

namespace Manin

theorem biquad_circle_lift (t : BiquadCircle) :
    ∃ x : ℚ, (x : BiquadCircle) = t ∧ (t = 0 → x = 0) := by
  by_cases h : t = 0
  · exact ⟨0, (AddCircle.coe_zero (1 : ℚ)).trans h.symm, fun _ => rfl⟩
  obtain ⟨x,hx⟩ : ∃ x : ℚ, (x : BiquadCircle) = t :=
    QuotientAddGroup.induction_on t (fun y => ⟨y,rfl⟩)
  exact ⟨x,hx,fun ht => (h ht).elim⟩

theorem biquad_integral_iff (x : ℚ) :
    (x : BiquadCircle) = 0 ↔ ∃ a : ℤ, (a : ℚ) = x := by
  simp only [AddCircle.coe_eq_zero_iff (1 : ℚ), zsmul_eq_mul, mul_one]

noncomputable def biquadAverage (f : BiquadFour → BiquadFour → ℚ)
    (x : BiquadFour) : ℚ := -(∑ h, f h x) / 4

theorem biquad_average_spec {f : BiquadFour → BiquadFour → ℚ} (hf : BiquadShift f) :
    biquadAverage f 0 = 0 ∧ ∀ t x,
      f t x = (biquadAverage f (x+t) - biquadAverage f t) - biquadAverage f x := by
  constructor
  · simp [biquadAverage,hf.2.1]
  intro t x
  have h : (∑ g, f (t+g) x) = ∑ g, f g x :=
    Equiv.sum_comp (Equiv.addLeft t) (fun g => f g x)
  have hc : Fintype.card BiquadFour = 4 := by
    change Fintype.card (ZMod 2 × ZMod 2) = 4
    rw [Fintype.card_prod,ZMod.card]
  simp only [hf.2.2,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold biquadAverage
  linarith only [h]

theorem biquad_rational_average {f : BiquadFour → BiquadFour → ℚ}
    (hf : BiquadShift f) :
    ∃ b : BiquadFour → ℚ, b 0 = 0 ∧ ∀ t x, f t x = (b (x+t) - b t) - b x :=
  ⟨biquadAverage f, biquad_average_spec hf⟩

theorem biquad_rational_unique {b c : BiquadFour → ℚ} (hb : b 0 = 0) (hc : c 0 = 0)
    (h : ∀ t x, (b (x+t) - b t) - b x = (c (x+t) - c t) - c x) : b = c := by
  funext x
  have hx := h x x
  have hd : ∀ x : BiquadFour, x+x = 0 := by decide
  rw [hd,hb,hc] at hx
  linarith only [hx]

end Manin
