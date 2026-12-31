import Manin.GroupHeight
import Mathlib.Topology.Algebra.Group.Basic

/-! §6. A fixed right translation of the open orbit. Bounded variation
at a singleton supplies finite height windows for the shifted data.
Conjugating the increment transports the local metric ratios. -/

namespace Manin

open Set

variable {G Y W : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For a right shift by k, an increment a acts on the shifted orbit
by the increment k⁻¹ a k in the original data. -/
theorem localMetricRatios_right_translate [ContinuousMul G] {P : Type*}
    {h : G → P → W} {orbit : G → P → Y}
    (hr : LocalMetricRatios h orbit) (k : G) :
    LocalMetricRatios (fun g => h (g*k)) (fun g => orbit (g*k)) := by
  intro L hL
  let c := fun a : G => k⁻¹ * a * k
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  obtain ⟨n, v, ρ, hρ, hp, h1, hd⟩ := hr (c '' L) (hL.image hc)
  refine ⟨n, v, fun i z => ρ i (c z.1, z.2),
    fun i => (hρ i).comp ((hc.comp continuous_fst).prodMk continuous_snd),
    fun i z => hp i (c z.1, z.2), ?_, ?_⟩
  · intro i y
    simpa only [c, mul_one, inv_mul_cancel] using h1 i y
  · intro a ha g x
    have H := hd (c a) (mem_image_of_mem c ha) (g*k) x
    rw [show g*k*c a = g*a*k by simp [c, mul_assoc]] at H
    exact H

variable [MeasurableSpace Y] [CompactSpace Y] [MeasurableSpace W]
    {Γ : Subgroup G} {D : CountingData Γ Y W} {κ : W →L[ℝ] ℝ}
    {u : G → W} {ξ : G → Y} (H : GroupHeight D κ u ξ) (k : G)

include H in
/-- An upper bound on the original height in terms of the shifted one.
It works for every point at the fixed translate. -/
theorem nilShift_window_bound :
    ∃ R : ℝ, ∀ γ : Γ, D.height γ ≤ Real.exp (‖κ‖ * R) * Real.exp (κ (u ((γ : G)*k))) := by
  obtain ⟨R, hR⟩ := bounded_variation_of_ratios H.ratios (isCompact_singleton (x := k))
  refine ⟨R, fun γ => ?_⟩
  have hd : ‖D.multiheight γ - u ((γ : G)*k)‖ ≤ R := by
    rw [norm_sub_rev]
    simpa only [one_mul, mul_one, H.rational] using hR k (mem_singleton k) 1 γ
  have he : κ (D.multiheight γ) - κ (u ((γ : G)*k)) ≤ ‖κ‖ * R := by
    rw [← map_sub]
    exact (le_abs_self _).trans ((κ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
  rw [← Real.exp_log (D.height_pos γ), ← H.pairing, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp he)

/-- Shift the sampling points and heights. The degree and both limiting
measures stay fixed. The old window is enlarged and then filtered by
the exact shifted height inequality. -/
noncomputable def nilShift (D : CountingData Γ Y W) (κ : W →L[ℝ] ℝ) (u : G → W)
    (ξ : G → Y) (H : GroupHeight D κ u ξ) (k : G) : CountingData Γ Y W :=
  let R := (nilShift_window_bound H k).choose
  { D with
    height := fun γ => Real.exp (κ (u ((γ : G)*k)))
    height_pos := fun _ => Real.exp_pos _
    window := fun B => (D.window (Real.exp (‖κ‖ * R) * B)).filter
      (fun γ => Real.exp (κ (u ((γ : G)*k))) ≤ B)
    mem_window := by
      intro B γ
      rw [Finset.mem_filter, D.mem_window]
      exact ⟨And.right, fun h => ⟨((nilShift_window_bound H k).choose_spec γ).trans
        (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le), h⟩⟩
    adelic := fun γ => ξ ((γ : G)*k)
    multiheight := fun γ => u ((γ : G)*k) }

@[simp]
theorem nilShift_omega : (nilShift D κ u ξ H k).omega = D.omega := rfl

@[simp]
theorem nilShift_beta : (nilShift D κ u ξ H k).beta = D.beta := rfl

@[simp]
theorem nilShift_b : (nilShift D κ u ξ H k).b = D.b := rfl

@[simp]
theorem nilShift_sigma : (nilShift D κ u ξ H k).sigma = D.sigma := rfl

@[simp]
theorem nilShift_multiheight (γ : Γ) :
    (nilShift D κ u ξ H k).multiheight γ = u ((γ : G)*k) := rfl

@[simp]
theorem nilShift_adelic (γ : Γ) :
    (nilShift D κ u ξ H k).adelic γ = ξ ((γ : G)*k) := rfl

@[simp]
theorem nilShift_height (γ : Γ) :
    (nilShift D κ u ξ H k).height γ = Real.exp (κ (u ((γ : G)*k))) := rfl

theorem groupHeight_nilShift [ContinuousMul G] :
    GroupHeight (nilShift D κ u ξ H k) κ (fun g => u (g*k)) (fun g => ξ (g*k)) := by
  refine ⟨fun γ => ?_, fun _ => rfl, fun _ => rfl,
    H.continuous.comp (continuous_id.mul continuous_const), ?_⟩
  · rw [nilShift_multiheight, nilShift_height, Real.log_exp]
  · simpa only [mul_assoc] using localMetricRatios_right_translate H.ratios k

end Manin
