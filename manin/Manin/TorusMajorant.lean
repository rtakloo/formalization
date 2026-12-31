import Mathlib.MeasureTheory.Integral.Prod

/-! Proposition 8.4. Averaging a pointwise majorant over an auxiliary
probability space gives a uniform bound on the counting integral. -/

namespace Manin

open MeasureTheory

variable {V Z K E : Type*} [MeasurableSpace Z] [MeasurableSpace K]
    {μ : Measure Z} [SFinite μ] {κ : Measure K} [IsProbabilityMeasure κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C M : ℝ}

theorem torus_majorant [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : V → Z → E} {B : V → Z × K → ℝ}
    (hC : 0 ≤ C) (hA : ∀ t, Measurable (A t))
    (hB : ∀ t, Integrable (B t) (μ.prod κ) ∧ (∫ p, B t p ∂μ.prod κ) ≤ M)
    (h : ∀ t, ∀ᵐ p ∂μ.prod κ, ‖A t p.1‖ ≤ C * B t p) :
    ∀ t, Integrable (A t) μ ∧ (∫ z, ‖A t z‖ ∂μ) ≤ C * M := by
  intro t
  obtain ⟨hi, hb⟩ := hB t
  have hc := hi.const_mul C
  have hp : Integrable (fun p : Z × K => A t p.1) (μ.prod κ) :=
    hc.mono' ((hA t).comp measurable_fst).aestronglyMeasurable (h t)
  constructor
  · simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hp.integral_prod_left
  · have hh := integral_mono_ae hp.norm hc (h t)
    rw [integral_fun_fst (fun z => ‖A t z‖), measureReal_univ_eq_one, one_smul,
      integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hb hC)

variable {Γ N : Type*} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ]
    [MeasurableSpace N] {dn : Measure N} [SFinite dn] [CompleteSpace E]

/-- Counting measure turns almost-everywhere integrability into integrability
on every slice, with an absolutely convergent sum of integrals. -/
theorem torus_count_unfold {F : Γ × N → E}
    (hF : Integrable F ((Measure.count : Measure Γ).prod dn)) :
    (∀ γ, Integrable (fun n => F (γ, n)) dn) ∧
    Summable (fun γ => ∫ n, F (γ, n) ∂dn) ∧
    (∫ p, F p ∂(Measure.count : Measure Γ).prod dn) = ∑' γ, ∫ n, F (γ, n) ∂dn := by
  refine ⟨Measure.ae_count_iff.mp hF.prod_right_ae,
    Summable.of_norm (integrable_count_iff.mp hF.integral_prod_left), ?_⟩
  rw [integral_prod F hF, integral_countable' hF.integral_prod_left]
  simp only [count_real_singleton, one_smul]

theorem torus_majorant_count [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : V → Γ × N → E} {B : V → (Γ × N) × K → ℝ}
    (hC : 0 ≤ C) (hA : ∀ t, Measurable (A t))
    (hB : ∀ t, Integrable (B t) (((Measure.count : Measure Γ).prod dn).prod κ) ∧
      (∫ p, B t p ∂((Measure.count : Measure Γ).prod dn).prod κ) ≤ M)
    (h : ∀ t, ∀ᵐ p ∂((Measure.count : Measure Γ).prod dn).prod κ, ‖A t p.1‖ ≤ C * B t p) :
    ∀ t, (∀ γ, Integrable (fun n => A t (γ, n)) dn) ∧
      Summable (fun γ => ∫ n, ‖A t (γ, n)‖ ∂dn) ∧
      (∑' γ, ∫ n, ‖A t (γ, n)‖ ∂dn) ≤ C * M ∧
      Summable (fun γ => ∫ n, A t (γ, n) ∂dn) ∧
      (∫ p, A t p ∂(Measure.count : Measure Γ).prod dn) = ∑' γ, ∫ n, A t (γ, n) ∂dn := by
  intro t
  obtain ⟨hi, hb⟩ := torus_majorant hC hA hB h t
  obtain ⟨hγ, hs, he⟩ := torus_count_unfold hi
  obtain ⟨_, hsn, hen⟩ := torus_count_unfold hi.norm
  exact ⟨hγ, hsn, hen.symm.le.trans hb, hs, he⟩

end Manin
