import Manin.FormulaFour

/-! Pass a limit from a family of approximations to the original test
when the error constants are independent of the tolerance. -/

namespace Manin

open Filter Topology

theorem tendsto_of_uniform_approximation {ι : Type*} {l : Filter ι} {f : ι → ℂ} {z : ℂ}
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (g : ι → ℂ) (w : ℂ), Tendsto g l (𝓝 w) ∧
      (∀ i, ‖f i - g i‖ ≤ δ * M) ∧ ‖z - w‖ ≤ δ * N) :
    Tendsto f l (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < M + 1 + N := by linarith
  let δ := ε / (M + 1 + N)
  have hd : 0 < δ := div_pos hε hp
  obtain ⟨g, w, hg, h1, h2⟩ := h δ hd
  filter_upwards [Metric.tendsto_nhds.mp hg δ hd] with i hi
  have ha : dist (f i) (g i) ≤ δ * M := by rw [dist_eq_norm]; exact h1 i
  have hb : dist w z ≤ δ * N := by rw [dist_comm, dist_eq_norm]; exact h2
  have he : δ * (M + 1 + N) = ε := div_mul_cancel₀ ε hp.ne'
  linarith [dist_triangle (f i) (g i) z, dist_triangle (g i) w z]

end Manin
