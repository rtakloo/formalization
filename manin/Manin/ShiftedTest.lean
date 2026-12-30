import Manin.Motion

/-! Uniform approximation in the removal of smoothing, §4, p. 30.
The enlarged support radius is fixed before the tolerance is chosen. -/

namespace Manin

open Set Filter Topology

variable {A V K : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace K] [Monoid K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- Close to the identity the shifted test is uniformly close to the
original test. Both vanish outside the same fixed enlarged ball. -/
theorem uniform_shifted_test (κ : V →L[ℝ] ℝ) {act : K × A → A} {F : K × A → V}
    (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hF : Continuous F) (hF1 : ∀ y, F (1,y) = 0)
    {φ : A → ℂ} {g : V → ℝ} (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) :
    ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ y w,
      ‖((Real.exp (-κ (F (k,y))) : ℂ) * φ (act (k,y)) * (g (w + F (k,y)) : ℂ)) -
        φ y * (g w : ℂ)‖ < ε ∧ (r < ‖w‖ → g w = 0 ∧ g (w + F (k,y)) = 0) := by
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport g) from hc).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  have hzero (w : V) (hw : M < ‖w‖) : g w = 0 := by
    by_contra hn
    exact (not_le.mpr hw) (hM w (subset_closure hn))
  have hsmall : ∀ᶠ k in 𝓝 (1 : K), ∀ y ∈ (univ : Set A), ‖F (k,y)‖ < 1 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    exact (hF.norm.tendsto (1,y)).eventually (gt_mem_nhds (by simp [hF1]))
  let r := M + 1
  refine ⟨r, fun ε hε => ?_⟩
  let err := fun p : K × A × V =>
    ‖(Real.exp (-κ (F (p.1,p.2.1))) : ℂ) * φ (act (p.1,p.2.1)) *
      (g (p.2.2 + F (p.1,p.2.1)) : ℂ) - φ p.2.1 * (g p.2.2 : ℂ)‖
  have herr : Continuous err := by
    unfold err
    fun_prop
  have hnear : ∀ᶠ k in 𝓝 (1 : K), ∀ p ∈ (univ : Set A) ×ˢ Metric.closedBall (0 : V) r,
      err (k,p) < ε := by
    apply (isCompact_univ.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    intro p _
    exact (herr.tendsto (1,p)).eventually (gt_mem_nhds (by simpa [err, ha1, hF1] using hε))
  filter_upwards [hsmall, hnear] with k hk hn y w
  by_cases hw : r < ‖w‖
  · have hw₀ := hzero w (by unfold r at hw; linarith)
    have hw₁ : g (w + F (k,y)) = 0 := by
      apply hzero
      have htri : ‖w‖ ≤ ‖w + F (k,y)‖ + ‖F (k,y)‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (w + F (k,y)) (F (k,y))
      unfold r at hw
      linarith [hk y (mem_univ _)]
    exact ⟨by simpa [hw₀, hw₁] using hε, fun _ => ⟨hw₀, hw₁⟩⟩
  · refine ⟨hn (y,w) ⟨mem_univ _, ?_⟩, fun h => (hw h).elim⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt hw

/-- Apply the continuous displacement on a compact neighborhood of the
identity to the metric variation at the rational points. -/
theorem eventually_shifted_test {P : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [LocallyCompactSpace K] {D : CountingData P A V} {h : K → P → V} {orbit : K → P → A}
    (κ : V →L[ℝ] ℝ) {act : K × A → A} (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    (ho1 : ∀ x, orbit 1 x = D.adelic x) (ho : ∀ k x, orbit k x = act (k,D.adelic x))
    {φ : A → ℂ} {g : V → ℝ} (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ x w,
      ‖(Real.exp (-κ (h k x - D.multiheight x)) : ℂ) * φ (orbit k x) *
        (g (w + (h k x - D.multiheight x)) : ℂ) - φ (D.adelic x) * (g w : ℂ)‖ < ε ∧
      (r < ‖w‖ → g w = 0 ∧ g (w + (h k x - D.multiheight x)) = 0) := by
  obtain ⟨L, hL, hN⟩ := exists_compact_mem_nhds (1 : K)
  obtain ⟨F, hF, hF1, hd⟩ := displacement_of_ratios hr hL
  obtain ⟨r, hshift⟩ := uniform_shifted_test κ ha ha1 hF hF1 hφ hg hc
  refine ⟨r, fun ε hε => ?_⟩
  filter_upwards [hN, hshift ε hε] with k hk hs x w
  have heq : h k x - D.multiheight x = F (k, D.adelic x) := by
    simpa only [one_mul, h1, ho1] using hd k hk 1 x
  rw [heq, ho]
  exact hs (D.adelic x) w

end Manin
