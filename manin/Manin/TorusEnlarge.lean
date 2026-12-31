import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.UrysohnsLemma

/-! Proposition 8.4. A fixed larger cutoff controls the original ball
uniformly over all sufficiently small translations. -/

namespace Manin

open Filter Set Topology

variable {K A V : Type*} [One K] [TopologicalSpace K] [TopologicalSpace A]
    [CompactSpace A] [NormedAddCommGroup V] [ProperSpace V]
    {F : K × A → V} {R : K × A → ℝ}

theorem torus_enlarge (hF : Continuous F) (hF1 : ∀ y, F (1,y) = 0)
    (hR : Continuous R) (hR1 : ∀ y, R (1,y) = 1) (hn : ∀ p, 0 ≤ R p) (r : ℝ) :
    ∃ b : V → ℝ, Continuous b ∧ HasCompactSupport b ∧ (∀ v, 0 ≤ b v) ∧
      ∀ᶠ k in 𝓝 (1 : K), ∀ y w,
        (Metric.closedBall (0 : V) r).indicator (fun _ => (1 : ℝ)) w ≤
          2 * (R (k,y) * b (w + F (k,y))) := by
  obtain ⟨b, hb, _, hc, h01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : V) (r + 1)) isClosed_empty (disjoint_empty _)
  have hdouble : Continuous (fun p => 2 * R p) := continuous_const.mul hR
  have hnear : ∀ᶠ k in 𝓝 (1 : K), ∀ y ∈ (univ : Set A),
      ‖F (k,y)‖ < 1 ∧ 1 < 2 * R (k,y) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have hs : ‖F (1,y)‖ < 1 := by simp [hF1]
    have hl : 1 < 2 * R (1,y) := by rw [hR1, mul_one]; exact one_lt_two
    exact ((hF.norm.tendsto (1,y)).eventually (gt_mem_nhds hs)).and
      ((hdouble.tendsto (1,y)).eventually (lt_mem_nhds hl))
  refine ⟨b, b.continuous, hc, fun v => (h01 v).1, ?_⟩
  filter_upwards [hnear] with k hk y w
  by_cases hw : w ∈ Metric.closedBall (0 : V) r
  · obtain ⟨hs, hl⟩ := hk y (mem_univ _)
    have hmem : w + F (k,y) ∈ Metric.closedBall (0 : V) (r + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
      exact (norm_add_le _ _).trans (add_le_add hw hs.le)
    rw [indicator_of_mem hw, show b (w + F (k,y)) = 1 from hb hmem, mul_one]
    exact hl.le
  · rw [indicator_of_not_mem hw]
    exact mul_nonneg zero_le_two (mul_nonneg (hn _) (h01 _).1)

end Manin
