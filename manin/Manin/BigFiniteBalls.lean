import Manin.BigPackOpen
import Manin.BigApplication

/-! Theorem 10.1. Every finite set of lattice points in a height ball
packs into an enlarged ball of finite mass. This constructs the finite
windows required in the counting argument. -/

namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {G X : Type*}

theorem big_windows_of_finite (i : X → G) (H : G → ℝ)
    (h : ∀ B : ℝ, {x | H (i x) ≤ B}.Finite) :
    ∃ D : ℝ → Finset X, ∀ B x, x ∈ D B ↔ H (i x) ≤ B :=
  ⟨fun B => (h B).toFinset,fun B _ => (h B).mem_toFinset⟩

variable [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (i : X → G) {H : G → ℝ}

theorem big_finite_balls_of_packing (Ω : Set G) {C : ℝ}
    (ho : MeasurableSet Ω) (hf : μ Ω ≠ ∞) (hp : 0 < μ.real Ω)
    (hd : Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y))
    (hC : 0 < C) (hdist : ∀ x, ∀ k ∈ Ω, H (i x * k) ≤ C * H (i x))
    (hfin : ∀ B, μ (bigBall H B) ≠ ∞) :
    ∀ B : ℝ, {x | H (i x) ≤ B}.Finite := by
  intro B
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (μ.real (bigBall H (C * B)) / μ.real Ω)
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq h n
  have ha : ∀ x ∈ s, bigPackingTranslate i Ω x ⊆ bigBall H (C * B) := by
    intro x hx z hz
    have hb : H (i x) ≤ B := hs hx
    have h' := hdist x ((i x)⁻¹ * z) hz
    rw [mul_inv_cancel_left] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left hb hC.le)
  have hb := big_packing μ (bigPackingTranslate i Ω)
    (fun x => ho.preimage (measurable_const_mul (i x)⁻¹))
    (fun x => (big_translate_mass i Ω μ x).trans_ne hf) hd
    (v := μ.real Ω) (fun x => congrArg ENNReal.toReal (big_translate_mass i Ω μ x))
    s (bigBall H (C * B)) (hfin _) ha
  rw [hcard] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hp).mp hn)

theorem big_finite_balls [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [OpensMeasurableSpace G]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (Γ : Subgroup G) [DiscreteTopology Γ]
    {A : Type*} [TopologicalSpace A] [CompactSpace A] {ξ : G → A}
    (hi : Function.Injective i) (hΓ : ∀ x, i x ∈ Γ) (hH : ∀ g, 0 < H g)
    (hr : LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => ξ g))
    (hfin : ∀ B, μ (bigBall H B) ≠ ∞) :
    ∀ B : ℝ, {x | H (i x) ≤ B}.Finite := by
  obtain ⟨Ω,C,_,_,_,ho,hf,hp,hd,hC,hdist⟩ := big_pack_open μ i Γ hi hΓ hH hr
  exact big_finite_balls_of_packing μ i Ω ho hf hp hd hC hdist hfin

end Manin
