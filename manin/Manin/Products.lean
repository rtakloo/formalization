import Manin.SlabLimits

/-! §4 of arXiv:2612.37749v1, pp. 30–31. Product tests in (4.8).
A bound on the support of the displacement test makes the sum finite.
The bound is auxiliary and does not impose a discontinuous test. -/

namespace Manin

open Filter Topology MeasureTheory

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- Compact support supplies an upper bound even for the zero test. -/
theorem exists_displacement_cutoff {q : ℝ → ℝ} (hq : HasCompactSupport q) :
    ∃ R : ℝ, ∀ z, R < z → q z = 0 := by
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport q) from hq).bddAbove
  refine ⟨R, fun z hz => ?_⟩
  by_contra hn
  exact (not_le.mpr hz) (hR (subset_closure (show z ∈ Function.support q from hn)))

/-- The finite window cuts off exactly at the given upper displacement. -/
theorem mem_exp_window_iff (D : CountingData P A V) {B : ℝ} (hB : 1 < B) (R : ℝ) (x : P) :
    x ∈ D.window (B * Real.exp R) ↔ Real.log (D.height x) - Real.log B ≤ R := by
  rw [D.mem_window, sub_le_iff_le_add, Real.log_le_iff_le_exp (D.height_pos x),
    Real.exp_add, Real.exp_log (zero_lt_one.trans hB), mul_comm B]

/-- Filter a common, larger finite window to recover the exact closed interval.
Both endpoints are retained. -/
theorem filter_window_eq_intervalPoints (D : CountingData P A V) {B u v R : ℝ}
    (hB : 1 < B) (hv : v ≤ R) :
    ((D.window (B * Real.exp R)).filter fun x =>
      Real.log (D.height x) - Real.log B ∈ Set.Icc u v) = intervalPoints D B u v := by
  ext x
  rw [Finset.mem_filter, intervalPoints, Finset.mem_filter, Set.mem_Icc,
    mem_exp_window_iff D hB, mem_exp_window_iff D hB]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.1.trans hv, h.2, h.1⟩⟩

variable [SMul ℝ V]

/-- Normalized integral of a product test against the discrete measure in (4.8). -/
noncomputable def productSum (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    (q : ℝ → ℝ) (R B : ℝ) : ℂ :=
  (∑ x ∈ D.window (B * Real.exp R), φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
    ((q (Real.log (D.height x) - Real.log B) / D.height x : ℝ) : ℂ)) /
      ((Real.log B ^ (D.b - 1) : ℝ) : ℂ)

/-- The finite expression sums the normalized weights over all of P. -/
theorem hasSum_productSum (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    {q : ℝ → ℝ} {R B : ℝ} (hB : 1 < B) (hR : ∀ z, R < z → q z = 0) :
    HasSum (fun x => φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
      ((q (Real.log (D.height x) - Real.log B) / D.height x : ℝ) : ℂ) /
        ((Real.log B ^ (D.b - 1) : ℝ) : ℂ)) (productSum D φ ψ q R B) := by
  rw [productSum, Finset.sum_div]
  apply hasSum_sum_of_ne_finset_zero
  intro x hx
  rw [mem_exp_window_iff D hB, not_le] at hx
  simp [hR _ hx]

/-- The value of the product sum is independent of the support bound. -/
theorem productSum_cutoff_independent (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    {q : ℝ → ℝ} {R S B : ℝ} (hB : 1 < B)
    (hR : ∀ z, R < z → q z = 0) (hS : ∀ z, S < z → q z = 0) :
    productSum D φ ψ q R B = productSum D φ ψ q S B :=
  (hasSum_productSum D φ ψ hB hR).unique (hasSum_productSum D φ ψ hB hS)

variable [TopologicalSpace A] [TopologicalSpace V]

/-- Open product-test form of (4.8), with real displacement tests.
In the application D.omega is restricted to the Brauer set, D.sigma is
the quotient measure carried by the normalized slice, and β occurs once. -/
def VagueProducts (D : CountingData P A V) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
    ∀ q : ℝ → ℝ, Continuous q → HasCompactSupport q →
      ∀ R : ℝ, (∀ z, R < z → q z = 0) →
        Tendsto (productSum D φ ψ q R) atTop
          (𝓝 (((∫ z, q z : ℝ) : ℂ) *
            ((D.beta : ℂ) * (∫ x, φ x ∂D.omega) * (∫ v, ψ v ∂D.sigma))))

end Manin
