import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The pole factor in the double integral of §20.3

In the normalized integral of TeX 3814–3823 the zeta factors appear as ζ(1+z/U)/U.
`zeta_pole_uniform`: uniformly for 0 < ‖z‖ ≤ M, (z/U)·ζ(1+z/U) → 1 as U → ∞, i.e.
ζ(1+z/U)/U = (1+o(1))/z. This is the part of "the integrand without the transforms
converges to 1/(zw)" (TeX 3822–3823) coming from ζ. It follows from Mathlib's
`riemannZeta_residue_one`.
-/

noncomputable section
namespace QuadraticTwists.Exceptions.Ratio
open Filter Topology

theorem zeta_pole_uniform (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ M →
      ‖(z/U) * riemannZeta (1 + z/U) - 1‖ ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one ε hε
  refine ⟨|M|/δ + 1, by positivity, fun U hU z hz hzM => ?_⟩
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hUc : (U:ℂ) ≠ 0 := by exact_mod_cast hU0.ne'
  set s : ℂ := 1 + z/U
  have hs1 : s ≠ 1 := by
    intro h
    have : z/U = 0 := by linear_combination h
    exact hz (by simpa [hUc] using this)
  have hdist : dist s 1 < δ := by
    rw [dist_eq_norm, show s - 1 = z/U by simp [s], norm_div, Complex.norm_real,
      Real.norm_of_nonneg hU0.le, div_lt_iff₀ hU0]
    have h1 : |M| < δ * U := by
      have : |M|/δ < U := by linarith
      rwa [div_lt_iff₀ hδ, mul_comm] at this
    linarith [le_abs_self M]
  have := hball (Set.mem_compl_singleton_iff.mpr hs1) hdist
  rw [dist_eq_norm] at this
  have he : s - 1 = z/U := by simp [s]
  rw [he] at this
  exact this.le

end QuadraticTwists.Exceptions.Ratio
