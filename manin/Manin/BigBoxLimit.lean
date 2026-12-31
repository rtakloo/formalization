import Manin.BigLogAngular
import Manin.BigTest

/-! Proposition 11.1 for positive orthant weights. Only the box estimate
and the translated compact tests of the tilted measure are needed here.
The test ratio allows vanishing local integrals. -/
namespace Manin

open MeasureTheory Filter Topology Asymptotics

variable {n : ℕ} {Y Ω : Type*} [MeasurableSpace Y]
    {ℓ ρ : Fin (n+1) → ℝ} {I T : Ω → ℝ} {ζ : Fin (n+1) → Ω → ℝ}
    {μ : Measure Y} {u : Y → Fin (n+1) → ℝ} {r : Fin (n+1) → ℝ}
    {H : Y → ℝ} {a : ℝ}
    (hH : ∀ y, 0 < H y) (hm : Measurable H) (ha : 0 < a)
    (hℓ : ∀ j, 0 < ℓ j) (hρ : ∀ j, 0 < ρ j)
    (hI : ∀ v, 0 < I v) (hζ : ∀ j v, 0 < ζ j v)
    (he : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)
    (hu : Measurable u) (hr : ∀ y, r ≤ u y)
    (hh : ∀ y, Real.log (H y) = ∑ j, ℓ j * u y j)
    (hb : VolumeBoxBound (bigTilt μ H a) u)
    (ht : ∀ ψ : (Fin (n+1) → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ y, ψ (u y - z) ∂bigTilt μ H a) atTop
        (𝓝 ((bigLeading ρ I ζ : ℂ) * ∫ x, ψ x)))

include hH hm ha hℓ hρ hI hζ he hu hr hh hb ht

theorem big_box_volume :
    (∀ B : ℝ, μ {y | H y ≤ B} < ⊤) ∧ 0 < bigConstant a ℓ ρ I ζ ∧
      Tendsto (fun B : ℝ => μ.real {y | H y ≤ B} / bigScale a (n+1) B)
        atTop (𝓝 (bigConstant a ℓ ρ I ζ)) ∧
      (fun B : ℝ => μ.real {y | H y ≤ B}) ~[atTop]
        (fun B => bigConstant a ℓ ρ I ζ * bigScale a (n+1) B) := by
  obtain ⟨M,hM,hs⟩ := big_slab_of_boxes ℓ hℓ hu hr hh hb
  have hv := big_log_plain ℓ hℓ hH hm hu hr hh hb ht
  simpa only [Fintype.card_fin] using
    (big_volume_asymptotic hH hm ha hℓ hρ hI hζ he rfl hM
      (by simpa only [Fintype.card_fin] using hs)
      (by simpa only [Fintype.card_fin,Nat.add_sub_cancel] using hv))

theorem big_box_test (s : Finset Ω) (hsame : ∀ v ∉ s, T v = I v) (htn : ∀ v ∈ s, 0 ≤ T v)
    {φ : Y → ℝ} {C : ℝ} (hf : Measurable φ) (hn : ∀ y, 0 ≤ φ y)
    (hc : 0 ≤ C) (hC : ∀ y, φ y ≤ C)
    (hw : ∀ ψ : (Fin (n+1) → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ y, (φ y : ℂ) * ψ (u y - z) ∂bigTilt μ H a) atTop
        (𝓝 ((bigLeading ρ T ζ : ℂ) * ∫ x, ψ x))) :
    Tendsto (fun B : ℝ => (∫ y in {y | H y ≤ B}, φ y ∂μ) / μ.real {y | H y ≤ B})
      atTop (𝓝 (∏ v ∈ s, T v / I v)) := by
  obtain ⟨M,hM,hs⟩ := big_slab_of_boxes ℓ hℓ hu hr hh hb
  have hv := big_log_plain ℓ hℓ hH hm hu hr hh hb ht
  have hw' := big_log_angular ℓ hℓ hH hm hu hr hh hb hf
    ⟨C,fun y => by simpa only [Real.norm_of_nonneg (hn y)] using hC y⟩ hw
  refine big_test_limit hH hm ha hℓ hρ hI hζ he rfl hM ?_ ?_ s hsame htn hf hn hc hC ?_
  · simpa only [Fintype.card_fin] using hs
  · simpa only [Fintype.card_fin,Nat.add_sub_cancel] using hv
  · simpa only [Fintype.card_fin,Nat.add_sub_cancel] using hw'

end Manin
