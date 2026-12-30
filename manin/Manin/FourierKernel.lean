import Manin.SmallBumps
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Basic

/-! §6.1, Step 1. A positive kernel of mass one, supported in an arbitrary
identity neighborhood, uniformly approximates a continuous orbit at one.
Invariance of the measure is only needed later for the character calculation. -/

namespace Manin

open MeasureTheory Filter Topology

variable {H : Type*} [One H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (μ : Measure H) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {U : Set H} {ε : ℝ}

/-- The norm can in particular be the sup norm on continuous functions. -/
theorem exists_fourier_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : H → E} (hF : Continuous F)
    (hU : U ∈ 𝓝 (1 : H)) (hε : 0 < ε) :
    ∃ k : C(H, ℝ), (∀ h, 0 ≤ k h) ∧ (∫ h, k h ∂μ) = 1 ∧ tsupport k ⊆ U ∧
      ‖(∫ h, k h • F h ∂μ) - F 1‖ < ε := by
  have hv : {h | ‖F h - F 1‖ < ε / 2} ∈ 𝓝 (1 : H) :=
    (hF.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨k,hk,_,hn,hs,hi,hp,ha⟩ := exists_group_bump μ (inter_mem hU hv)
  refine ⟨⟨k,hk⟩,hn,hi,hs.trans Set.inter_subset_left,?_⟩
  letI := hp
  have hfi : Integrable F (bumpMeasure μ k) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : ∀ᵐ h ∂bumpMeasure μ k, ‖F h - F 1‖ ≤ ε / 2 :=
    ha.mono fun _ hh => (show ‖F _ - F 1‖ < ε / 2 from hh.2).le
  have he : (∫ h, F h - F 1 ∂bumpMeasure μ k) = (∫ h, k h • F h ∂μ) - F 1 := by
    rw [integral_sub hfi (integrable_const _), integral_bumpMeasure hk hn F]
    simp
  change ‖(∫ h, k h • F h ∂μ) - F 1‖ < ε
  rw [← he]
  refine (norm_integral_le_of_norm_le_const hb).trans_lt ?_
  simpa using half_lt_self hε

/-- For a continuous action written as R h x, the averaged function has the
pointwise convolution formula and the error bound holds in the sup norm. -/
theorem exists_action_fourier_kernel {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {R : H → X → X} (hR : Continuous (Function.uncurry R)) (h1 : ∀ x, R 1 x = x)
    (f : C(X, ℂ)) (hU : U ∈ 𝓝 (1 : H)) (hε : 0 < ε) :
    ∃ k : C(H, ℝ), (∀ h, 0 ≤ k h) ∧ (∫ h, k h ∂μ) = 1 ∧ tsupport k ⊆ U ∧
      ∃ g : C(X, ℂ), (∀ x, g x = ∫ h, k h • f (R h x) ∂μ) ∧ ‖g - f‖ < ε := by
  let F : C(H, C(X, ℂ)) := (f.comp ⟨Function.uncurry R,hR⟩).curry
  have he : F 1 = f := by
    ext x
    exact congrArg f (h1 x)
  obtain ⟨k,hn,hi,hs,hk⟩ := exists_fourier_kernel μ F.continuous hU hε
  rw [he] at hk
  have hfi : Integrable (fun h => k h • F h) μ :=
    (k.continuous.smul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ⟨k,hn,hi,hs,_,fun x => ContinuousMap.integral_apply hfi x,hk⟩

end Manin
