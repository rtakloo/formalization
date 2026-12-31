import Manin.RelativeFubini
import Manin.NilScalar

/-! Conclusion in (S). Use the sum of integrals from Proposition 8.4
on the product of counting measure and unipotent Haar measure. Keep
the original simultaneous direction filter throughout. -/

namespace Manin
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

variable {K N Y W : Type*} [Group K] [MeasurableSpace K] {Γ : Subgroup K}
    [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace N] {dn : Measure N} [SFinite dn]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {H : Γ × N → ℝ} {u : Γ × N → W} {y : Γ × N → Y} {ψ : W → ℝ}
    {ν : Measure (Γ × N)} {ω : Measure Y} {B : Set Y} {β : ℝ≥0}
    {dw : Measure W} {l : Filter W}

theorem relative_window
    (hν : ν = ((Measure.count : Measure Γ).prod dn).withDensity (fun z => ENNReal.ofReal (H z)))
    (hH : Measurable H) (hH₀ : ∀ z, 0 ≤ H z) (hu : Measurable u) (hy : Measurable y)
    (hc : Continuous ψ) (hn : ∀ w, 0 ≤ ψ w)
    (h : ∀ φ : Y → ℂ, Continuous φ →
      TorusPartial Γ dn (torusOriginal H u y φ (fun w => (ψ w : ℂ))) l
        (((β : ℝ) : ℂ) * (∫ z in B, φ z ∂ω) * ∫ w, (ψ w : ℂ) ∂dw)) :
    (∀ t, IsFiniteMeasure (nilWindow ν u ψ t)) ∧
    ∀ φ : Y → ℂ, Continuous φ →
      Tendsto (fun t => ∫ g, φ (y g) ∂nilWindow ν u ψ t) l
        (𝓝 ((∫ z, φ z ∂(β • ω.restrict B)) * ((∫ w, ψ w ∂dw : ℝ) : ℂ))) := by
  have hm (φ : Y → ℂ) (hφ : Continuous φ) (t : W) :
      Measurable (torusOriginal H u y φ (fun w => (ψ w : ℂ)) t) :=
    (Complex.continuous_ofReal.measurable.comp hH).mul ((hφ.measurable.comp hy).mul
      ((Complex.continuous_ofReal.comp hc).measurable.comp (((continuous_id.sub (continuous_const (y := t))).measurable).comp hu)))
  have ht : ∀ᵐ z ∂(Measure.count : Measure Γ).prod dn, ENNReal.ofReal (H z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · obtain ⟨C,hC⟩ := (relative_fubini (hm (fun _ => 1) continuous_const)
      (h _ continuous_const)).1
    intro t
    have hi := (hC t).1.re
    have hj : Integrable (fun g => ψ (u g - t)) ν := by
      rw [hν,integrable_withDensity_iff_integrable_smul' hH.ennreal_ofReal ht]
      simpa only [torusOriginal,one_mul,← Complex.ofReal_mul,Complex.ofReal_re,
        ENNReal.toReal_ofReal (hH₀ _),smul_eq_mul] using hi
    exact isFiniteMeasure_withDensity_ofReal hj.2
  · intro φ hφ
    have hl := (relative_fubini (hm φ hφ) (h φ hφ)).2
    rw [integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul,← integral_complex_ofReal]
    refine hl.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [nil_window_integral hu hc hn,hν,
      integral_withDensity_eq_integral_toReal_smul hH.ennreal_ofReal ht]
    simp only [torusOriginal, ENNReal.toReal_ofReal (hH₀ _), Complex.real_smul]

end Manin
