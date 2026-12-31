import Manin.ApproxLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! Proposition 8.4. A probability average may depend on the tolerance,
while the integrated majorant must be uniform in the translation. -/

namespace Manin

open MeasureTheory Filter Topology

variable {Z K V : Type*} [MeasurableSpace Z] [MeasurableSpace K]
    {μ : Measure Z} [SFinite μ] {l : Filter V} {J : ℂ}
    {F : V → Z → ℂ} {maj : V → Z → ℝ} {M : ℝ}

theorem torus_shrink (hF : ∀ t, Integrable (F t) μ)
    (hm : ∀ t, Integrable (maj t) μ ∧ (∫ z, maj t z ∂μ) ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (κ : Measure K) (G : V → Z × K → ℂ),
      IsProbabilityMeasure κ ∧ (∀ t, Integrable (G t) (μ.prod κ)) ∧
      (∀ t, ∀ᵐ p ∂μ.prod κ, ‖F t p.1 - G t p‖ ≤ ε * maj t p.1) ∧
      Tendsto (fun t => ∫ p, G t p ∂μ.prod κ) l (𝓝 J)) :
    Tendsto (fun t => ∫ z, F t z ∂μ) l (𝓝 J) := by
  refine tendsto_of_uniform_approximation (abs_nonneg M) (le_refl 0) ?_
  intro ε hε
  obtain ⟨κ, G, hκ, hG, he, ht⟩ := h ε hε
  letI : IsProbabilityMeasure κ := hκ
  refine ⟨_, J, ht, ?_, by simp⟩
  intro t
  have hiF : Integrable (fun p : Z × K => F t p.1) (μ.prod κ) := by
    simpa only [mul_one] using (hF t).mul_prod (integrable_const (μ := κ) (1 : ℂ))
  have hiM : Integrable (fun p : Z × K => maj t p.1) (μ.prod κ) := by
    simpa only [mul_one] using (hm t).1.mul_prod (integrable_const (μ := κ) (1 : ℝ))
  have hd := norm_integral_le_of_norm_le
    (f := fun p : Z × K => F t p.1 - G t p) (g := fun p => ε * maj t p.1)
    (hiM.const_mul ε) (he t)
  simp only [integral_sub hiF (hG t), integral_fun_fst (F t), integral_const_mul,
    integral_fun_fst (maj t), measureReal_univ_eq_one, one_smul] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left ((hm t).2.trans (le_abs_self M)) hε.le)

end Manin
