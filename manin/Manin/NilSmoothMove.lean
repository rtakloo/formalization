import Manin.NilWeighted
import Manin.NilExp
import Manin.NilRatios

/-! §6. Uniform motion of a smoothed height cutoff. In logarithmic
coordinates changing B adds the same translation to both arguments.
Any larger window gives the same weighted sum. -/

namespace Manin

open Filter Topology Set

variable {W : ℝ → ℂ} {R : ℝ}

/-- Every finite superset of the window gives the same normalized sum.
This allows two different height functions to use one index set. -/
theorem nil_smooth_superset {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [SMul ℝ V] (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    {B : ℝ} {S : Finset P} (hB : 0 < B) (hc : ∀ z > R, W (Real.exp z) = 0)
    (hsub : D.window (B * Real.exp R) ⊆ S) :
    nilSmooth D φ ψ W R B =
      (∑ x ∈ S, φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) * W (D.height x / B)) /
        (scale D.b B : ℂ) := by
  unfold nilSmooth
  refine congrArg (fun a : ℂ => a / (scale D.b B : ℂ)) (Finset.sum_subset hsub ?_)
  intro x _ hx
  rw [D.mem_window, not_le] at hx
  have hp := div_pos (D.height_pos x) hB
  have hl : R < Real.log (D.height x / B) := by
    rw [Real.lt_log_iff_exp_lt hp, lt_div_iff₀ hB, mul_comm]
    exact hx
  have hz := hc _ hl
  rw [Real.exp_log hp] at hz
  rw [hz, mul_zero]

/-- The additional points in an enlarged height window carry zero weight. -/
theorem nil_smooth_enlarge {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [SMul ℝ V] (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    {B R' : ℝ} (hB : 0 < B) (hR' : R ≤ R') (hc : ∀ z > R, W (Real.exp z) = 0) :
    nilSmooth D φ ψ W R B = nilSmooth D φ ψ W R' B := by
  refine nil_smooth_superset D φ ψ hB hc (S := D.window (B * Real.exp R')) ?_
  intro x hx
  rw [D.mem_window] at hx ⊢
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR') hB.le)

variable {G Y V : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] {Γ : Subgroup G} {D : CountingData Γ Y V}
    {κ : V →L[ℝ] ℝ} {u : G → V} {ξ : G → Y} (H : GroupHeight D κ u ξ)

include H

/-- The uniform estimate itself needs no cutoff or compact support
when the logarithmic test is already uniformly continuous. -/
theorem nil_smooth_move_of_uniform (hw : UniformContinuous (W ∘ Real.exp))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (1 : G), ∀ B : ℝ, 0 < B → ∀ γ : Γ,
      ‖W (Real.exp (κ (u ((γ : G)*h))) / B) - W (D.height γ / B)‖ ≤ ε := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuous_iff.mp hw ε hε
  obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.mp (κ.continuous.continuousAt (x := 0)) δ hδ
  filter_upwards [nil_groupHeight_variation H η hη] with h hh B hB γ
  have hd : dist (u ((γ : G)*h) - u γ) 0 < η := by
    rw [dist_zero_right]
    exact hh γ
  have ht : dist (κ (u ((γ : G)*h)) - Real.log B) (Real.log (D.height γ) - Real.log B) < δ := by
    rw [Real.dist_eq, sub_sub_sub_cancel_right]
    simpa only [Real.dist_eq, map_zero, sub_zero, map_sub, H.rational, H.pairing] using hc hd
  simpa only [Function.comp_apply, dist_eq_norm, Real.exp_sub, Real.exp_log hB,
    Real.exp_log (D.height_pos γ)] using (hnear ht).le

/-- Specialization to the continuous compactly supported window with
the same cutoff parameters used in the comparison of finite sums. -/
theorem nil_smooth_move (hW : ContinuousOn W (Ioi 0))
    (hk : HasCompactSupport (fun x : Ioi (0 : ℝ) => W x)) (_hR : 0 < R)
    (_hc : ∀ z > R, W (Real.exp z) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (1 : G), ∀ B : ℝ, 0 < B → ∀ γ : Γ,
      ‖W (Real.exp (κ (u ((γ : G)*h))) / B) - W (D.height γ / B)‖ ≤ ε :=
  nil_smooth_move_of_uniform H
    ((compact_nil_exp hk).uniformContinuous_of_continuous (continuous_nil_exp hW)) ε hε

end Manin
