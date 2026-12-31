import Manin.ComplexGroup
import Manin.NilWeights

/-! Corollary 6.4. Derive the enlarged-box variation estimate for the
group weight from the local metric ratios of Lemma 4.1 and the action
on the compact space of adelic points. -/

namespace Manin

open Filter Set Topology

variable {K A V : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace A]
    [CompactSpace A] {ξ : K → A} {act : K × A → A} {φ : A → ℂ}

/-- Right translation gives a uniformly small change in the adelic test
even when the translating orbit itself is not compact. -/
theorem nil_adelic_variation (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g)) (hφ : Continuous φ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (1 : K), ∀ g, ‖φ (ξ (g*h)) - φ (ξ g)‖ ≤ ε := by
  have hv : ∀ᶠ h in 𝓝 (1 : K), ∀ y ∈ (univ : Set A), ‖φ (act (h,y)) - φ y‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    exact (((hφ.comp ha).sub (hφ.comp continuous_snd)).norm.tendsto (1,y)).eventually
      (gt_mem_nhds (by simpa [h1] using hε))
  filter_upwards [hv] with h hh g
  rw [he]
  exact (hh (ξ g) (mem_univ _)).le

variable [LocallyCompactSpace K] [MeasurableSpace A] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] {Γ : Subgroup K} {D : CountingData Γ A V}
    {κ : V →L[ℝ] ℝ} {u : K → V} (H : GroupHeight D κ u ξ)

include H

theorem nil_groupHeight_variation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (1 : K), ∀ g, ‖u (g*h) - u g‖ < ε := by
  filter_upwards [uniform_variation_of_ratios H.ratios hε] with h hh g
  simpa only [Subgroup.coe_one, one_mul] using hh g (1 : Γ)

/-- The relative error is controlled by the displacement alone. -/
theorem nil_inverse_height_variation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (1 : K), ∀ g,
      |Real.exp (-κ (u (g*h))) - Real.exp (-κ (u g))| ≤ ε * Real.exp (-κ (u g)) := by
  have hc : Continuous (fun v => Real.exp (-κ v)) :=
    Real.continuous_exp.comp κ.continuous.neg
  obtain ⟨δ, hδ, hd⟩ :=
    Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  filter_upwards [nil_groupHeight_variation H δ hδ] with h hh g
  have hsmall : |Real.exp (-κ (u (g*h) - u g)) - 1| < ε := by
    have hnear : dist (u (g*h) - u g) 0 < δ := by rw [dist_zero_right]; exact hh g
    simpa only [Real.dist_eq, map_zero, neg_zero, Real.exp_zero] using hd hnear
  have heq : Real.exp (-κ (u (g*h))) - Real.exp (-κ (u g)) =
      (Real.exp (-κ (u (g*h) - u g)) - 1) * Real.exp (-κ (u g)) := by
    rw [sub_mul, one_mul, ← Real.exp_add,
      show -κ (u (g*h) - u g) + -κ (u g) = -κ (u (g*h)) by rw [map_sub]; ring]
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le

/-- Fixed radius, uniform in both the group element and the translate. -/
theorem nil_groupWeight_variation (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g)) {ψ : V → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : K), ∀ t g,
      ‖groupWeight κ u ξ φ ψ t (g*h) - groupWeight κ u ξ φ ψ t g‖ ≤
        ε * (if ‖u g - t‖ ≤ r then Real.exp (-κ (u g)) else 0) := by
  obtain ⟨P, hP⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  refine nil_weight_variation (w := fun g => Real.exp (-κ (u g))) (φ := fun g => φ (ξ g))
    (u := u) (fun _ => (Real.exp_pos _).le) (nil_inverse_height_variation H)
    ⟨P, fun g => hP (ξ g) (mem_univ _)⟩ (nil_adelic_variation ha h1 he hφ) ?_ hψ hk
  intro ε hε
  filter_upwards [nil_groupHeight_variation H ε hε] with h hh g
  exact (hh g).le

end Manin
