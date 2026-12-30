import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-! Proposition 3.1. Separate the local mass factors from the integrals
against probability measures in the product defining Peyre's measure. -/

namespace Manin
open MeasureTheory Set
open scoped NNReal ENNReal

variable {Y : Type*} [MeasurableSpace Y]

/-- The full local measure normalized to a probability when nonzero and finite. -/
noncomputable def peyreProbability (μ : Measure Y) : Measure Y :=
  ProbabilityTheory.cond μ univ

noncomputable def peyreScale (μ : Measure Y) : ℝ≥0 := (μ univ).toNNReal

theorem peyreScale_real (μ : Measure Y) : (peyreScale μ : ℝ) = μ.real univ := rfl

theorem peyreProbability_isProbabilityMeasure {μ : Measure Y} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsProbabilityMeasure (peyreProbability μ) :=
  ProbabilityTheory.cond_isProbabilityMeasure (Measure.measure_univ_ne_zero.mpr hμ)

theorem peyreScale_smul_probability {μ : Measure Y} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    μ = peyreScale μ • peyreProbability μ := by
  change μ = ((peyreScale μ : ℝ≥0) : ℝ≥0∞) • peyreProbability μ
  rw [peyreScale, ENNReal.coe_toNNReal (measure_ne_top _ _), peyreProbability,
    ProbabilityTheory.cond, Measure.restrict_univ, smul_smul,
    ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top _ _), one_smul]

variable {Ω : Type*} {X : Ω → Type*} [∀ v, MeasurableSpace (X v)]
    {μ m : ∀ v, Measure (X v)} {a : Ω → ℝ≥0} {ψ : ∀ v, X v → ℂ} {M : ℝ} {b : ℂ}

/-- Scaling each local integral multiplies the unordered product by the
product of the masses. Neither product needs to be nonzero. -/
theorem hasProd_scaled_integrals (hμ : ∀ v, μ v = a v • m v)
    (ha : HasProd (fun v => (a v : ℝ)) M)
    (hb : HasProd (fun v => ∫ x, ψ v x ∂m v) b) :
    HasProd (fun v => ∫ x, ψ v x ∂μ v) ((M : ℂ) * b) := by
  have ha' : HasProd (fun v => (a v : ℂ)) (M : ℂ) :=
    ha.map Complex.ofRealHom Complex.continuous_ofReal
  refine (ha'.mul hb).congr_fun fun v => ?_
  rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

/-- Apply the local normalization to arbitrary finite nonzero measures. -/
theorem hasProd_peyre_integrals [∀ v, IsFiniteMeasure (μ v)] (hμ : ∀ v, μ v ≠ 0)
    (hM : HasProd (fun v => (μ v).real univ) M)
    (hb : HasProd (fun v => ∫ x, ψ v x ∂peyreProbability (μ v)) b) :
    HasProd (fun v => ∫ x, ψ v x ∂μ v) ((M : ℂ) * b) :=
  hasProd_scaled_integrals (fun v => peyreScale_smul_probability (hμ v)) hM hb

end Manin
