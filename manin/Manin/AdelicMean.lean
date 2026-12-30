import Manin.BoundaryEscape
import Manin.HeightMarginal
import Manin.Untwisted
import Manin.VolumeBound

/-! §4, pp. 28–29. The mean of (4.4) and the real height-test version
of (4.5) used to remove smoothing. Apply the untwisted volume limit
to the adelic test multiplied by the clopen Brauer indicator. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {P A Y V Z W ι : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace V]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : V ≃L[ℝ] W × Z) {D : CountingData P A V} {i : ℝ} {S : Set A}
    {ν : Measure Y} {ξ : Y → A} {u : Y → W} {da : Measure Z}

/-- The measure ν lives on the restricted product Y of local open orbits.
The Brauer condition is pulled back along ξ. The factor i is the lattice index. -/
noncomputable def adelicMean (D : CountingData P A V) (i : ℝ) (S : Set A)
    (ν : Measure Y) (ξ : Y → A) (u : Y → W) (da : Measure Z)
    (φ : A → ℂ) (g : V → ℝ) (t : V) : ℂ :=
  ((D.beta : ℂ) / (i : ℂ)) * ∫ y in ξ ⁻¹' S,
    φ (ξ y) * (heightMarginal e da g (u y - (e t).1) : ℂ) ∂ν

variable [TopologicalSpace A] [OpensMeasurableSpace A]

theorem adelicMean_bound [CompactSpace A] [da.IsAddHaarMeasure]
    (D : CountingData P A V) (i : ℝ) (S : Set A)
    (hb : VolumeBoxBound ν u) (hξ : Measurable ξ) (hu : Measurable u)
    {φ : A → ℂ} {g : V → ℝ} (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖adelicMean e D i S ν ξ u da φ g t‖ ≤ M := by
  obtain ⟨M, hp, hm⟩ := norm_integral_box_test_le hb hξ hu hφ
    (continuous_heightMarginal e da hg hc) (compact_heightMarginal e da hc)
  refine ⟨‖(D.beta : ℂ) / (i : ℂ)‖ * M, mul_nonneg (norm_nonneg _) hp, fun t => ?_⟩
  rw [adelicMean, norm_mul]
  exact mul_le_mul_of_nonneg_left (hm _ _) (norm_nonneg _)

omit [MeasurableSpace V] in
/-- On every translated boundary window the integrand is integrable.
This is the finiteness supplied by the first assertion of Proposition 3.1. -/
theorem integrable_adelic_test [CompactSpace A] [da.IsAddHaarMeasure]
    (S : Set A) (hb : VolumeBoxBound ν u) (hξ : Measurable ξ) (hu : Measurable u)
    {φ : A → ℂ} {g : V → ℝ} (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g)
    (t : V) :
    Integrable (fun y => φ (ξ y) * (heightMarginal e da g (u y - (e t).1) : ℂ))
      (ν.restrict (ξ ⁻¹' S)) :=
  (integrable_box_test hb hξ hu hφ (continuous_heightMarginal e da hg hc)
    (compact_heightMarginal e da hc) (e t).1).restrict

/-- Boundary-only escape suffices. No condition on the lift coordinates
is involved. The factor i from the marginal cancels the denominator. -/
theorem meanLimit_of_untwisted [BorelSpace V] [Preorder W]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] {dt : Measure V}
    {dw : Measure W} [dw.IsAddHaarMeasure] [da.IsAddHaarMeasure] {ω : Measure A}
    (hi : 0 < i) (hdt : dt.map e = (ENNReal.ofReal i)⁻¹ • dw.prod da)
    (hξ : Measurable ξ) (hs : IsClopen S) (hω : D.omega = ω.restrict S)
    (hv : UntwistedLimit ν ξ u ω dw)
    {l : Filter ι} {t : ι → V} (ht : Tendsto (fun j => (e (t j)).1) l atTop) :
    MeanLimit D dt l t (adelicMean e D i S ν ξ u da) := by
  intro φ g hφ hg hc
  have hl := untwistedLimit_restrict hv hξ hs φ _ hφ
    (continuous_heightMarginal e da hg hc) (compact_heightMarginal e da hc)
  have h := (hl.comp ht).const_mul ((D.beta : ℂ) / (i : ℂ))
  rw [integral_heightMarginal e hi hdt hg hc, Complex.ofReal_mul, ← hω] at h
  have hn : (i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
  have hid (x y : ℂ) : ((D.beta : ℂ) / (i : ℂ)) * (x * ((i : ℂ) * y)) =
      (D.beta : ℂ) * x * y := by
    field_simp
    ring
  rw [hid] at h
  exact h

end Manin
