import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability

/-! Lemma 6.3. Conditioning on the tube rescales only the transverse measure
of each product chart, leaving the additive normal measure unchanged. -/

namespace Manin

open MeasureTheory

variable {D Y Z : Type*} [MeasurableSpace D] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure D} {ν : Measure Y} {σ : Measure Z} {U V : Set D} {A : Set (Y × Z)}
    {c : Y × Z → D}

/-- The identity also holds for degenerate masses under the definition of
conditional measure. A positive finite tube mass makes it a probability. -/
theorem padic_chart_cond_law [SFinite σ] (hUV : U ⊆ V)
    (hlaw : ((ν.prod σ).restrict A).map c = μ.restrict U) :
    ((((μ V)⁻¹ • ν).prod σ).restrict A).map c = (ProbabilityTheory.cond μ V).restrict U := by
  have hprod : ((μ V)⁻¹ • ν).prod σ = (μ V)⁻¹ • ν.prod σ := by
    ext s hs
    rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs, lintegral_smul_measure]
  rw [hprod, Measure.restrict_smul, Measure.map_smul, hlaw, ProbabilityTheory.cond,
    Measure.restrict_smul, Measure.restrict_restrict_of_subset hUV]

theorem padic_chart_cond_sfinite (μ : Measure D) (V : Set D) (ν : Measure Y) [SFinite ν] :
    SFinite ((μ V)⁻¹ • ν) := inferInstance

end Manin
