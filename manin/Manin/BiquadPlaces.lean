import Manin.BiquadImage
import Manin.BiquadFields

/-! Example 9.3. The two sign images at finite and real places,
computed inside Galois overfields containing both square roots. -/
namespace Manin

variable {E : Type*} [Field E] {x y : E}

theorem biquad_image_top_iff (C : AddSubgroup BiquadFour) : C = ⊤ ↔ Nat.card C = 4 := by
  have h : Nat.card BiquadFour = 4 := by simp [BiquadFour]
  constructor
  · rintro rfl
    rw [Nat.card_congr (AddSubgroup.topEquiv (G := BiquadFour)).toEquiv,h]
  · intro hc
    exact C.eq_top_of_card_eq (hc.trans h.symm)

theorem biquad_three_image [Algebra ℚ_[3] E] [IsGalois ℚ_[3] E]
    (hx : x ^ 2 = algebraMap ℚ_[3] E 2) (hy : y ^ 2 = algebraMap ℚ_[3] E 3) :
    IsLocallyConstant (biquadSigns hx hy) ∧ biquadImage hx hy = ⊤ := by
  obtain ⟨hc,hd⟩ := biquad_image_card hx hy
  exact ⟨hc,(biquad_image_top_iff _).mpr (hd.trans (biquad_three_degree
    (x := x) (y := y) (by rw [hx,map_ofNat]) (by rw [hy,map_ofNat])))⟩

theorem biquad_finite_image (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] E] [IsGalois ℚ_[p] E]
    (hx : x ^ 2 = algebraMap ℚ_[p] E 13) (hy : y ^ 2 = algebraMap ℚ_[p] E 17) :
    IsLocallyConstant (biquadSigns hx hy) ∧ biquadImage hx hy ≠ ⊤ := by
  obtain ⟨hc,hd⟩ := biquad_image_card hx hy
  have hle := hd.le.trans (biquad_finite_degree (x := x) (y := y) p
    (by rw [hx,map_ofNat]) (by rw [hy,map_ofNat]))
  exact ⟨hc,fun h => by rw [(biquad_image_top_iff _).mp h] at hle; exact absurd hle (by decide)⟩

theorem biquad_real_image [Algebra ℝ E] [IsGalois ℝ E]
    (hx : x ^ 2 = algebraMap ℝ E 13) (hy : y ^ 2 = algebraMap ℝ E 17) :
    IsLocallyConstant (biquadSigns hx hy) ∧ biquadImage hx hy ≠ ⊤ := by
  obtain ⟨hc,hd⟩ := biquad_image_card hx hy
  have h1 := hd.trans (biquad_real_degree (x := x) (y := y)
    (by rw [hx,map_ofNat]) (by rw [hy,map_ofNat]))
  exact ⟨hc,fun h => by rw [(biquad_image_top_iff _).mp h] at h1; exact absurd h1 (by decide)⟩

end Manin
