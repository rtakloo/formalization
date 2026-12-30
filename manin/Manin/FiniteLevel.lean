import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Basic

/-! Proposition 6.1, Step 1. Average a continuous orbit over a small
compact subgroup. The right action on points produces left translation
of the averaging variable, so normalized left Haar measure suffices. -/

namespace Manin

open MeasureTheory TopologicalSpace Filter Topology

variable {K G H X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : C(X, ℂ)} {A : H → X → X} {ε : ℝ}

/-- The average is fixed by the level subgroup and by the earlier action. -/
theorem finite_level_average [Group K] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableMul K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {Φ : K → C(X, ℂ)} {R : K → X → X} (hΦ : Continuous Φ)
    (hR : ∀ k g x, Φ g (R k x) = Φ (k * g) x)
    (hprev : ∀ g h x, Φ g (A h x) = Φ g x) (hsmall : ∀ g, ‖Φ g - f‖ ≤ ε) :
    ‖(∫ g, Φ g ∂μ) - f‖ ≤ ε ∧
      (∀ k x, (∫ g, Φ g ∂μ) (R k x) = (∫ g, Φ g ∂μ) x) ∧
      ∀ h x, (∫ g, Φ g ∂μ) (A h x) = (∫ g, Φ g ∂μ) x := by
  have hi : Integrable Φ μ :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, fun k x => ?_, fun h x => ?_⟩
  · have he : (∫ g, Φ g - f ∂μ) = (∫ g, Φ g ∂μ) - f := by
      rw [integral_sub hi (integrable_const f)]
      simp
    rw [← he]
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun g => Φ g - f) (Eventually.of_forall hsmall)
  · rw [ContinuousMap.integral_apply hi, ContinuousMap.integral_apply hi]
    simp_rw [hR]
    exact integral_mul_left_eq_self (fun g => Φ g x) k
  · rw [ContinuousMap.integral_apply hi, ContinuousMap.integral_apply hi]
    simp_rw [hprev]

theorem eventually_small_orbit [One G] [TopologicalSpace G] {Φ : G → C(X, ℂ)}
    (hΦ : ContinuousAt Φ 1) (h1 : Φ 1 = f) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ‖Φ g - f‖ < ε :=
  (hΦ.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [h1] using hε))

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Level : Subgroup G → Prop} {R : G → X → X}

/-- The supply of compact subgroups representing finite level is explicit.
There is no need for them to be open in the whole ambient group. -/
theorem exists_finite_level_approximation
    (hLevel : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G, Level K ∧ IsCompact (K : Set G) ∧
      (K : Set G) ⊆ U)
    {Φ : G → C(X, ℂ)} (hΦ : Continuous Φ) (h1 : Φ 1 = f)
    (hR : ∀ k g x, Φ g (R k x) = Φ (k * g) x)
    (hprev : ∀ g h x, Φ g (A h x) = Φ g x) (hε : 0 < ε) :
    ∃ K : Subgroup G, Level K ∧ IsCompact (K : Set G) ∧
      ∃ F : C(X, ℂ), ‖F - f‖ < ε ∧ (∀ k ∈ K, ∀ x, F (R k x) = F x) ∧
        ∀ h x, F (A h x) = F x := by
  obtain ⟨K,hlev,hK,hsub⟩ := hLevel {g | ‖Φ g - f‖ < ε / 2}
    (eventually_small_orbit hΦ.continuousAt h1 (half_pos hε))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : PositiveCompacts K)
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K))⟩
  have hc : Continuous (fun g : K => Φ g) := hΦ.comp continuous_subtype_val
  have hs (g : K) : ‖Φ g - f‖ ≤ ε / 2 :=
    (show ‖Φ g - f‖ < ε / 2 from hsub g.property).le
  obtain ⟨hb,hi,hp⟩ := finite_level_average μ (R := fun k : K => R k) (A := A)
    hc (fun k g => hR k g) (fun g => hprev g) hs
  exact ⟨K,hlev,hK,_,hb.trans_lt (half_lt_self hε),fun k hk => hi ⟨k,hk⟩,hp⟩

/-- Normalization of the preceding action ensures that each translate
is still invariant under it. -/
theorem exists_finite_level_of_action
    (hLevel : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G, Level K ∧ IsCompact (K : Set G) ∧
      (K : Set G) ⊆ U)
    (hc : Continuous (Function.uncurry R)) (h1 : ∀ x, R 1 x = x)
    (hmul : ∀ k g x, R g (R k x) = R (k * g) x)
    (hnormal : ∀ g h x, ∃ u, R g (A h x) = A u (R g x))
    (hf : ∀ h x, f (A h x) = f x) (hε : 0 < ε) :
    ∃ K : Subgroup G, Level K ∧ IsCompact (K : Set G) ∧
      ∃ F : C(X, ℂ), ‖F - f‖ < ε ∧ (∀ k ∈ K, ∀ x, F (R k x) = F x) ∧
        ∀ h x, F (A h x) = F x := by
  let Φ : C(G, C(X, ℂ)) := (f.comp ⟨Function.uncurry R,hc⟩).curry
  have hΦ : Φ 1 = f := by
    ext x
    exact congrArg f (h1 x)
  refine exists_finite_level_approximation hLevel Φ.continuous hΦ
    (fun k g x => congrArg f (hmul k g x)) ?_ hε
  intro g h x
  obtain ⟨u,hu⟩ := hnormal g h x
  exact (congrArg f hu).trans (hf u (R g x))

end Manin
