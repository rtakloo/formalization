import Manin.Motion

/-! Proposition 11.2. A fixed fiber height has uniformly small relative
variation, and the finite-window condition persists under every shift.
The compact adelic space for metric ratios and the compact local model
for test functions can be different spaces. -/

namespace Manin

open Set Filter Topology

theorem big_exp_compare {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ‖Real.log x - Real.log y‖ ≤ ε) :
    x ≤ Real.exp ε * y ∧ y ≤ Real.exp ε * x := by
  rw [Real.norm_eq_abs] at h
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp h
  constructor
  · simpa only [Real.exp_log hx,Real.exp_add,Real.exp_log hy] using
      Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h₁)
  · simpa only [Real.exp_log hx,Real.exp_add,Real.exp_log hy] using
      Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h₂)

variable {K Y : Type*} [Group K] [TopologicalSpace K]
    [TopologicalSpace Y] [CompactSpace Y] {orbit : K → Y} {H : K → ℝ}
    (hH : ∀ g, 0 < H g)
    (hr : LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => orbit g))

include hH hr in
theorem big_shift_windows {Γ : Subgroup K} {W : ℝ → Finset Γ}
    (hw : ∀ B γ, γ ∈ W B ↔ H γ ≤ B) :
    ∃ A : K → ℝ → Finset Γ, ∀ k B γ, γ ∈ A k B ↔ H ((γ : K) * k) ≤ B := by
  classical
  choose R hR using fun k : K =>
    bounded_variation_of_ratios hr (isCompact_singleton (x := k))
  refine ⟨fun k B => (W (Real.exp (R k) * B)).filter
    (fun γ => H ((γ : K) * k) ≤ B),?_⟩
  intro k B γ
  rw [Finset.mem_filter,hw]
  refine ⟨And.right,fun ht => ⟨?_,ht⟩⟩
  have h := big_exp_compare (hH ((γ : K) * k)) (hH γ) (hR k k (mem_singleton k) γ ())
  exact h.2.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)

include hH hr in
theorem big_shift_distortion [LocallyCompactSpace K] (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in 𝓝 (1 : K), ∀ g, H (g * k) ≤ Real.exp ε * H g ∧
      H g ≤ Real.exp ε * H (g * k) := by
  filter_upwards [uniform_variation_of_ratios hr he] with k hk g
  exact big_exp_compare (hH _) (hH _) (hk g ()).le

include hH hr in
theorem big_height_continuous [LocallyCompactSpace K] [ContinuousMul K] :
    Continuous H := by
  have hc : Continuous (fun g => Real.log (H g)) := by
    refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε he => ?_
    have ht : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 (1 : K)) := by
      simpa only [id_eq,inv_mul_cancel] using
        ((continuous_const (y := g⁻¹)).mul continuous_id).tendsto g
    filter_upwards [ht.eventually (uniform_variation_of_ratios hr he)] with x hx
    simpa only [mul_inv_cancel_left,dist_eq_norm] using hx g ()
  exact (Real.continuous_exp.comp hc).congr (fun g => Real.exp_log (hH g))

variable {X : Type*} [TopologicalSpace X] {ξ : K → X} {act : K × X → X}

theorem big_local_continuous (ha : Continuous act)
    (he : ∀ g k, ξ (g*k) = act (k,ξ g)) : Continuous ξ := by
  refine (ha.comp (continuous_id.prodMk (continuous_const (y := ξ 1)))).congr ?_
  intro k
  simpa using (he 1 k).symm

theorem big_local_variation [CompactSpace X] (ha : Continuous act)
    (he : ∀ g k, ξ (g*k) = act (k,ξ g)) {f : X → ℝ} (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in 𝓝 (1 : K), ∀ g, |f (ξ (g*k)) - f (ξ g)| ≤ ε := by
  let d : K × X → ℝ := fun z => |f (act z) - f (act (1,z.2))|
  have hc : Continuous d := ((hf.comp ha).sub
    ((hf.comp ha).comp (continuous_const.prodMk continuous_snd))).abs
  have hu : ∀ᶠ k in 𝓝 (1 : K), ∀ x ∈ (univ : Set X), d (k,x) < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact (hc.tendsto (1,x)).eventually (gt_mem_nhds (by simpa [d] using hε))
  filter_upwards [hu] with k hk g
  have h1 : act (1,ξ g) = ξ g := by simpa using (he g 1).symm
  simpa only [d,h1,he g k] using (hk (ξ g) (mem_univ _)).le

end Manin
