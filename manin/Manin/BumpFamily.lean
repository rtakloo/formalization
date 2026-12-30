import Manin.Removal
import Manin.Comparison

/-! Proposition 4.3. Package the two estimates for a family of admissible
bumps near the identity. The arithmetic case must provide this family,
including finite right level and the normalization of its measures. -/

namespace Manin

open Filter Set MeasureTheory Topology

variable {P A V K ι : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace K] [Monoid K] [MeasurableSpace K]

/-- The family may be restricted to sufficiently small bumps. The same
family works for the bounds and the comparisons, for all tests. -/
structure SmoothingFamily (D : CountingData P A V) (κ : V →L[ℝ] ℝ)
    (K : Type*) [TopologicalSpace K] [Monoid K] [MeasurableSpace K] where
  h : K → P → V
  orbit : K → P → A
  act : K × A → A
  continuous_act : Continuous act
  act_one : ∀ y, act (1,y) = y
  ratios : LocalMetricRatios h orbit
  height_one : ∀ x, h 1 x = D.multiheight x
  orbit_eq : ∀ k x, orbit k x = act (k,D.adelic x)
  bumps : Set (Measure K)
  probability : ∀ μ ∈ bumps, IsProbabilityMeasure μ
  small : ∀ U ∈ 𝓝 (1 : K), ∃ μ ∈ bumps, ∀ᵐ k ∂μ, k ∈ U
  bounded : ∀ μ ∈ bumps, SmoothedBound μ h κ

variable {D : CountingData P A V} {κ : V →L[ℝ] ℝ} {dt : Measure V}
    {l : Filter ι} {t : ι → V} {mean : (A → ℂ) → (V → ℝ) → V → ℂ}

/-- Equation (4.7) for each fixed member of the chosen family. -/
def BumpError (F : SmoothingFamily D κ K) (l : Filter ι) (t : ι → V)
    (mean : (A → ℂ) → (V → ℝ) → V → ℂ) : Prop :=
  ∀ μ ∈ F.bumps, ∀ (φ : A → ℂ) (g : V → ℝ), Continuous φ → Continuous g →
    HasCompactSupport g → Tendsto
      (fun i => (∫ k, transportedSum κ F.h F.orbit φ g (t i) k ∂μ) - mean φ g (t i)) l (𝓝 0)

theorem smallBumpComparison_of_error {F : SmoothingFamily D κ K} (he : BumpError F l t mean) :
    SmallBumpComparison κ F.h F.orbit l t mean := by
  intro φ g hφ hg hc U hU
  obtain ⟨μ, hm, hs⟩ := F.small U hU
  exact ⟨μ, F.probability μ hm, hs, he μ hm φ g hφ hg hc⟩

variable [CompactSpace A] [ProperSpace V] [LocallyCompactSpace K]

/-- Select one bump in a compact neighborhood to prove (4.6).
This selection does not depend on the test or the center. -/
theorem boxMass_of_family (F : SmoothingFamily D κ K)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) :
    ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r) := by
  obtain ⟨L, hL, hn⟩ := exists_compact_mem_nhds (1 : K)
  obtain ⟨μ, hm, hs⟩ := F.small L hn
  letI := F.probability μ hm
  obtain ⟨R, hu⟩ := motion_of_ratios (D := D) F.ratios F.height_one hL hs
  intro r
  refine boxMass_of_smoothedBound (r := r) (R := R) (L := ‖κ‖ * R) ?_ ?_ (F.bounded μ hm)
  · intro t v hv
    rwa [Metric.mem_closedBall, dist_eq_norm] at hv
  filter_upwards [hu] with k hk x
  refine ⟨hk x, ?_⟩
  rw [← hh, add_comm, ← sub_le_iff_le_add, ← map_sub]
  exact (le_abs_self _).trans ((κ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hk x) (norm_nonneg _)))

theorem translatedAlong_of_family [OpensMeasurableSpace K]
    (F : SmoothingFamily D κ K) (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hm : MeanLimit D dt l t mean) (he : BumpError F l t mean) : TranslatedAlong D dt l t :=
  translatedAlong_of_comparison hh (boxMass_of_family F hh) F.continuous_act F.act_one
    F.ratios F.height_one F.orbit_eq hm (smallBumpComparison_of_error he)

end Manin
