import Manin.Products

/-! §4. Pass a limit to arbitrary compact tests when one nonnegative
cutoff dominates the errors and its integrals converge. -/

namespace Manin

open Filter MeasureTheory Topology

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ι → Measure X} {ν : Measure X} {l : Filter ι}
    {F G : X → ℂ} {c : X → ℝ}

theorem norm_integral_sub_cutoff (ρ : Measure X) [IsFiniteMeasureOnCompacts ρ]
    (hF : Continuous F) (hFk : HasCompactSupport F)
    (hG : Continuous G) (hGk : HasCompactSupport G)
    (hc : Continuous c) (hck : HasCompactSupport c) {δ : ℝ}
    (he : ∀ x, ‖F x - G x‖ ≤ δ * c x) :
    ‖(∫ x, F x ∂ρ) - ∫ x, G x ∂ρ‖ ≤ δ * ∫ x, c x ∂ρ := by
  rw [← integral_sub (hF.integrable_of_hasCompactSupport hFk)
    (hG.integrable_of_hasCompactSupport hGk), ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hc.integrable_of_hasCompactSupport hck).const_mul δ)
    (Eventually.of_forall he)

theorem tendsto_integral_of_cutoff [IsFiniteMeasureOnCompacts ν]
    (hμ : ∀ᶠ i in l, IsFiniteMeasureOnCompacts (μ i))
    (hF : Continuous F) (hFk : HasCompactSupport F)
    (hc : Continuous c) (hck : HasCompactSupport c)
    (hl : Tendsto (fun i => ∫ x, c x ∂μ i) l (𝓝 (∫ x, c x ∂ν)))
    (ha : ∀ δ : ℝ, 0 < δ → ∃ G : X → ℂ, Continuous G ∧ HasCompactSupport G ∧
      (∀ x, ‖F x - G x‖ ≤ δ * c x) ∧
      Tendsto (fun i => ∫ x, G x ∂μ i) l (𝓝 (∫ x, G x ∂ν))) :
    Tendsto (fun i => ∫ x, F x ∂μ i) l (𝓝 (∫ x, F x ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := |∫ x, c x ∂ν| + 1
  have hm : (∫ x, c x ∂ν) < M := lt_add_of_le_of_pos (le_abs_self _) one_pos
  have hp : 0 < 2 * M + 1 := by unfold M; positivity
  let δ := ε / (2 * M + 1)
  have hd : 0 < δ := div_pos hε hp
  obtain ⟨G,hG,hGk,he,hlim⟩ := ha δ hd
  filter_upwards [hμ, hl.eventually (gt_mem_nhds hm), Metric.tendsto_nhds.mp hlim δ hd]
    with i hi hmi hgi
  letI := hi
  have h1 : dist (∫ x, F x ∂μ i) (∫ x, G x ∂μ i) ≤ δ * M := by
    rw [dist_eq_norm]
    exact (norm_integral_sub_cutoff (μ i) hF hFk hG hGk hc hck he).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hmi) hd.le)
  have h2 : dist (∫ x, G x ∂ν) (∫ x, F x ∂ν) ≤ δ * M := by
    rw [dist_comm, dist_eq_norm]
    exact (norm_integral_sub_cutoff ν hF hFk hG hGk hc hck he).trans
      (mul_le_mul_of_nonneg_left hm.le hd.le)
  have heq : δ * (2 * M + 1) = ε := div_mul_cancel₀ ε hp.ne'
  linarith [dist_triangle (∫ x, F x ∂μ i) (∫ x, G x ∂μ i) (∫ x, F x ∂ν),
    dist_triangle (∫ x, G x ∂μ i) (∫ x, G x ∂ν) (∫ x, F x ∂ν)]

end Manin
