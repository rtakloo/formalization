import QuadraticTwists.LogLower
import QuadraticTwists.JointCutoff

/-! # Transfer across two negligible exceptional sets and open upper rays -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Real Finset Filter Topology MeasureTheory
open scoped Classical

variable {n : ℕ → ℕ}

theorem loss_liminf (ρ ω : Vector n) (A T E F : Event n)
    {C M : ℝ} (hn : ∀ k i, 0 ≤ ρ k i) (hb : ∀ k i, ρ k i ≤ C * ω k i)
    (hu : ∀ᶠ k in atTop, ∑ i, ρ k i ≤ M)
    (he : Tendsto (fun k => ∑ i ∈ E k, ω k i) atTop (𝓝 0))
    (hf : Tendsto (fun k => ∑ i ∈ F k, ω k i) atTop (𝓝 0))
    (hs : ∀ k, A k ⊆ T k ∪ E k ∪ F k) :
    liminf (fun k => ∑ i ∈ A k, ρ k i) atTop ≤ liminf (fun k => ∑ i ∈ T k, ρ k i) atTop := by
  let mass := fun (D : Event n) k => ∑ i ∈ D k, ρ k i
  have up (D : Event n) : ∀ᶠ k in atTop, mass D k ≤ M :=
    hu.mono fun k hk => (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn k i)).trans hk
  have lo (D : Event n) : ∀ᶠ k in atTop, 0 ≤ mass D k :=
    Eventually.of_forall fun k => sum_nonneg fun i _ => hn k i
  have h (D : Event n) (x : ℝ) := le_liminf_iff (x := x)
    (isBoundedUnder_of_eventually_le (up D)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (lo D))
  apply (h T _).mpr
  intro p hp
  obtain ⟨q,hq,hq'⟩ := exists_between hp
  have hl := (he.add hf).const_mul C
  rw [add_zero,mul_zero] at hl
  filter_upwards [(h A _).mp le_rfl q hq',hl.eventually_lt_const (sub_pos.mpr hq)] with k hk ht
  have pair (S U : Finset (Fin (n k))) :
      ∑ i ∈ S ∪ U, ρ k i ≤ (∑ i ∈ S, ρ k i) + ∑ i ∈ U, ρ k i := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hn k i)
  have hi := (sum_le_sum_of_subset_of_nonneg (hs k) (fun i _ _ => hn k i)).trans
    (pair _ _)
  have bound (S : Finset (Fin (n k))) : ∑ i ∈ S, ρ k i ≤ C * ∑ i ∈ S, ω k i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hb k i
  dsimp only [mass] at hk ⊢
  rw [mul_add] at ht
  linarith only [hi,pair (T k) (E k),bound (E k),bound (F k),hk,ht]

theorem normal_ray (l : ℝ) :
    Tendsto (fun ξ => normalMass (Set.Ioi (l+ξ))) (𝓝[>] 0) (𝓝 (normalMass (Set.Ioi l))) := by
  have h : Tendsto (fun ξ => ∫ x, (Set.Ioi (l+ξ)).indicator bell x)
      (𝓝[>] 0) (𝓝 (∫ x, (Set.Ioi l).indicator bell x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖bell x‖)
      (Eventually.of_forall fun _ => bell_integrable.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun _ => ae_of_all _ fun x => norm_indicator_le_norm_self bell x)
      bell_integrable.norm ?_
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      by_cases hx : l < x
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hx))]
          with ξ hξ
        have he : l+ξ < x := by change ξ < x-l at hξ; linarith
        simp [Set.indicator,hx,he]
      · filter_upwards [self_mem_nhdsWithin] with ξ hξ
        have he : ¬l+ξ < x := by change 0 < ξ at hξ; linarith
        simp [Set.indicator,hx,he]
  simp_rw [integral_indicator measurableSet_Ioi] at h
  exact h.div_const _

end QuadraticTwists.Gaussian
