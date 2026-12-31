import Manin.Motion

/-! Proposition 8.4. The same displacement controls the projected
height and the exponential weight including the inverse modulus. -/

namespace Manin

open Filter Topology

variable {K P A W V : Type*} [TopologicalSpace K] [Monoid K] [LocallyCompactSpace K]
    [TopologicalSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : K → P → W} {orbit : K → P → A} {j : K → ℝ}

theorem torus_motion (hr : LocalMetricRatios h orbit) (pr : W →L[ℝ] V)
    (κ : W →L[ℝ] ℝ) (hj : Continuous j) (hn : ∀ k, 0 ≤ j k) (hj1 : j 1 = 1) :
    ∃ (F : K × A → V) (R : K × A → ℝ),
      Continuous F ∧ (∀ y, F (1,y) = 0) ∧ Continuous R ∧
      (∀ y, R (1,y) = 1) ∧ (∀ z, 0 ≤ R z) ∧
      ∀ᶠ k in 𝓝 (1 : K), ∀ p,
        pr (h k p) = pr (h 1 p) + F (k, orbit 1 p) ∧
        j k * Real.exp (-κ (h k p)) = Real.exp (-κ (h 1 p)) * R (k, orbit 1 p) := by
  obtain ⟨L, hL, hN⟩ := exists_compact_mem_nhds (1 : K)
  obtain ⟨D, hD, hD1, hd⟩ := displacement_of_ratios hr hL
  refine ⟨fun z => pr (D z), fun z => j z.1 * Real.exp (-κ (D z)),
    pr.continuous.comp hD, ?_,
    (hj.comp continuous_fst).mul (Real.continuous_exp.comp (κ.continuous.comp hD).neg),
    ?_, fun z => mul_nonneg (hn z.1) (Real.exp_pos _).le, ?_⟩
  · intro y
    simp [hD1]
  · intro y
    simp [hj1, hD1]
  · filter_upwards [hN] with k hk p
    have hdiff : h k p - h 1 p = D (k, orbit 1 p) := by
      simpa only [one_mul] using hd k hk 1 p
    have hadd : h k p = h 1 p + D (k, orbit 1 p) := by
      rw [add_comm, ← hdiff, sub_add_cancel]
    constructor
    · rw [hadd, map_add]
    · rw [hadd, map_add, neg_add, Real.exp_add, mul_left_comm]

end Manin
