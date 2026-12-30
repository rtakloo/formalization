import Manin.SliceSplit

/-! §6.1. The integral splitting in SliceSplit follows for all integrable
tests from a measurable chart pushing forward a product with density. -/
namespace Manin
open MeasureTheory Filter

variable {D Z G : Type*} [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace G]
    {m : Measure Z} {μ : Measure G} {ν : Measure D} {d : Z × G → D} {W : Z × G → ℝ}

theorem slice_density_integral (hd : Measurable d) (hw : Measurable W) (hn : ∀ p, 0 ≤ W p)
    (hν : ν = Measure.map d ((m.prod μ).withDensity fun p => ENNReal.ofReal (W p)))
    (F : D → ℂ) (hi : Integrable F ν) :
    Integrable (fun p => (W p : ℂ) * F (d p)) (m.prod μ) ∧
    (∫ r, F r ∂ν) = ∫ p, (W p : ℂ) * F (d p) ∂m.prod μ := by
  subst ν
  have hf := hi.aestronglyMeasurable
  have ht : ∀ᵐ p ∂m.prod μ, ENNReal.ofReal (W p) < ⊤ :=
    Eventually.of_forall fun p => ENNReal.ofReal_lt_top
  rw [integrable_map_measure hf hd.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal ht] at hi
  rw [integral_map hd.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal ht]
  simp_rw [ENNReal.toReal_ofReal (hn _), Complex.real_smul] at hi ⊢
  exact ⟨hi,trivial⟩

end Manin
