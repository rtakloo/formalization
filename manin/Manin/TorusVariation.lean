import Manin.ShiftedTest

/-! Proposition 8.4. The same enlarged support ball works for every
tolerance in the comparison of a complex test with its translate. -/

namespace Manin

open Set Filter Topology

variable {A V K : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace K] [Monoid K]
    [NormedAddCommGroup V] [ProperSpace V]

theorem torus_variation {act : K × A → A} {F : K × A → V} {R : K × A → ℝ}
    (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hF : Continuous F) (hF1 : ∀ y, F (1,y) = 0)
    (hR : Continuous R) (hR1 : ∀ y, R (1,y) = 1)
    {φ : A → ℂ} {ψ : V → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hk : HasCompactSupport ψ) :
    ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ y w,
      ‖φ y * ψ w - (R (k,y) : ℂ) * (φ (act (k,y)) * ψ (w + F (k,y)))‖ ≤ ε ∧
        (r < ‖w‖ → ψ w = 0 ∧ ψ (w + F (k,y)) = 0) := by
  obtain ⟨M, hM⟩ := hk.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hzero (w : V) (hw : M < ‖w‖) : ψ w = 0 := by
    by_contra hn
    exact (not_le.mpr hw) (hM w (subset_closure hn))
  have hsmall : ∀ᶠ k in 𝓝 (1 : K), ∀ y ∈ (univ : Set A), ‖F (k,y)‖ < 1 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    exact (hF.norm.tendsto (1,y)).eventually (gt_mem_nhds (by simp [hF1]))
  let r := M + 1
  refine ⟨r, fun ε hε => ?_⟩
  let err := fun p : K × A × V =>
    ‖φ p.2.1 * ψ p.2.2 - (R (p.1,p.2.1) : ℂ) *
      (φ (act (p.1,p.2.1)) * ψ (p.2.2 + F (p.1,p.2.1)))‖
  have herr : Continuous err := by
    unfold err
    fun_prop
  have hnear : ∀ᶠ k in 𝓝 (1 : K), ∀ p ∈ (univ : Set A) ×ˢ Metric.closedBall (0 : V) r,
      err (k,p) < ε := by
    apply (isCompact_univ.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    intro p _
    exact (herr.tendsto (1,p)).eventually
      (gt_mem_nhds (by simpa [err, ha1, hF1, hR1] using hε))
  filter_upwards [hsmall, hnear] with k hs hn y w
  by_cases hw : r < ‖w‖
  · have hw₀ := hzero w (by unfold r at hw; linarith)
    have hw₁ : ψ (w + F (k,y)) = 0 := by
      apply hzero
      have htri : ‖w‖ ≤ ‖w + F (k,y)‖ + ‖F (k,y)‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (w + F (k,y)) (F (k,y))
      unfold r at hw
      linarith [hs y (mem_univ _)]
    exact ⟨by simpa [hw₀, hw₁] using hε.le, fun _ => ⟨hw₀, hw₁⟩⟩
  · refine ⟨(hn (y,w) ⟨mem_univ _, ?_⟩).le, fun h => (hw h).elim⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt hw

end Manin
