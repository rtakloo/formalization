import Manin.ProductDensity
import Manin.VolumeFunctional
import Manin.BoundaryFunctional
import Manin.DenseLimits
import Manin.Untwisted

/-! §3, Proposition 3.1. Pass from finite products to general adelic
tests. The zero boundary phase encodes the vanishing conclusion. -/

namespace Manin
open MeasureTheory Filter Topology

variable {Y W A : Type*} [MeasurableSpace Y] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] [Preorder W]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {ν : Measure Y} {u : Y → W} {χ : Y → ℂ} {ξ : Y → A} {e : A → ℂ}
    {ω : Measure A} [IsFiniteMeasure ω] {dw : Measure W}

def BoundaryVolumeLimit (ν : Measure Y) (ξ : Y → A) (u : Y → W) (χ : Y → ℂ)
    (ω : Measure A) (e : A → ℂ) (dw : Measure W) (S : Set C(A, ℂ)) : Prop :=
  ∀ f ∈ S, ∀ ψ : W → ℂ, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun t => ∫ y, f (ξ y) * χ y * ψ (u y - t) ∂ν) atTop
      (𝓝 ((∫ a, f a * e a ∂ω) * ∫ x, ψ x ∂dw))

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]

theorem boundaryVolumeLimit_of_products (p : ∀ i, C(A, X i))
    (hp : ∀ x y, x ≠ y → ∃ i, p i x ≠ p i y)
    (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hχ : Measurable χ) (hn : ∀ y, ‖χ y‖ ≤ 1) (hξ : Measurable ξ)
    (he : Measurable e) (hbound : ∀ a, ‖e a‖ ≤ 1)
    (ht : BoundaryVolumeLimit ν ξ u χ ω e dw (coordinateProducts p)) :
    BoundaryVolumeLimit ν ξ u χ ω e dw Set.univ := by
  intro f _ ψ hc hk
  obtain ⟨M,L,hM,hL⟩ := exists_volume_functional hb hu hχ hn hξ hc hk
  let P := boundaryFunctional ω he hbound (∫ x, ψ x ∂dw)
  have htest (g) (hg : g ∈ coordinateProducts p) :
      Tendsto (fun t => L t g) atTop (𝓝 (P g)) := by
    simp only [hL,P,boundaryFunctional_apply]
    exact ht g hg ψ hc hk
  simpa only [hL,P,boundaryFunctional_apply] using
    tendsto_of_dense_test_span hM (dense_span_coordinateProducts p hp) htest f

omit [CompactSpace A] [BorelSpace W] [OpensMeasurableSpace A] [IsFiniteMeasure ω] in
theorem untwistedLimit_of_boundary
    (h : BoundaryVolumeLimit ν ξ u (fun _ => 1) ω (fun _ => 1) dw Set.univ) :
    UntwistedLimit ν ξ u ω dw := by
  intro φ g hφ hg hk
  have hc := Complex.continuous_ofReal.comp hg
  have hs := hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  simpa only [ContinuousMap.coe_mk,Function.comp_apply,mul_one,integral_complex_ofReal] using
    h ⟨φ,hφ⟩ (Set.mem_univ _) _ hc hs

end Manin
