import Manin.PeyreScale
import Manin.ProbabilityTests
import Manin.ProductModel

/-! Proposition 3.1. Construct the finite boundary measure from a product
of local probabilities and the scalar of total masses. Evaluate the global
test without ever dividing by a local test integral. -/

namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped NNReal NumberField

variable {Ω : Type} {X : Ω → Type*} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    (hμ : ∀ v, μ v ≠ 0) {Z : Type*} [MeasurableSpace Z]
    {r : (∀ v, X v) → Z} {M pX : ℝ≥0} {f : Z → ℂ}
    {s : Finset Ω} {ψ : ∀ v, X v → ℂ}

noncomputable def peyreMeasure (pX M : ℝ≥0) (r : (∀ v, X v) → Z)
    (hμ : ∀ v, μ v ≠ 0) : Measure Z := by
  letI : ∀ v, IsProbabilityMeasure (peyreProbability (μ v)) :=
    fun v => peyreProbability_isProbabilityMeasure (hμ v)
  exact (pX * M) • (Measure.infinitePi (fun v => peyreProbability (μ v))).map r

theorem finite_peyreMeasure (pX M : ℝ≥0) (r : (∀ v, X v) → Z) :
    IsFiniteMeasure (peyreMeasure pX M r hμ) := by
  letI : ∀ v, IsProbabilityMeasure (peyreProbability (μ v)) :=
    fun v => peyreProbability_isProbabilityMeasure (hμ v)
  unfold peyreMeasure
  infer_instance

theorem peyre_test_integral (pX : ℝ≥0) (hr : Measurable r) (hf : Measurable f)
    (hM : HasProd (fun v => (μ v).real univ) (M : ℝ))
    (hm : ∀ v ∈ s, Measurable (ψ v)) (h1 : ∀ v ∉ s, ∀ y, ψ v y = 1)
    (ht : ∀ x, f (r x) = ∏ v ∈ s, ψ v (x v)) :
    (∫ z, f z ∂peyreMeasure pX M r hμ) = (pX : ℂ) * ∏' v, ∫ y, ψ v y ∂μ v := by
  letI : ∀ v, IsProbabilityMeasure (peyreProbability (μ v)) :=
    fun v => peyreProbability_isProbabilityMeasure (hμ v)
  have h := hasProd_peyre_integrals hμ hM
    (hasProd_probability_test_integral (fun v => peyreProbability (μ v)) s ψ hm h1)
  rw [peyreMeasure, integral_smul_nnreal_measure, integral_map hr.aemeasurable
    hf.aestronglyMeasurable, NNReal.smul_def, Complex.real_smul, NNReal.coe_mul,
    Complex.ofReal_mul, mul_assoc, h.tprod_eq]
  simp only [ht]

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type} [Fintype I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {g : (↥S ⊕ T) → ℂ} {a : ℕ → ℂ} {lU lX raw : Ω → ℂ} {c : ℝ≥0} {ρ : I → ℝ}

/-- Realize the boundary scalar of a product model from the two local
integral formulas, the Artin identities and the normalized measure. -/
theorem productFactors_of_peyre (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω)
    (hX : ∀ i, lX (e i) = lU (e i) * boundaryZeta (V := V) F i)
    (hraw : ∀ i, Sum.elim g a i = (lU (e i))⁻¹ * raw (e i))
    (hw : ∀ v, (∫ y, ψ v y ∂μ v) = (lX v)⁻¹ * raw v)
    (hpX : (pX : ℝ) = (c : ℝ) * ∏ j, ρ j)
    (hr : Measurable r) (hf : Measurable f)
    (hM : HasProd (fun v => (μ v).real univ) (M : ℝ))
    (hm : ∀ v ∈ s, Measurable (ψ v)) (h1 : ∀ v ∉ s, ∀ y, ψ v y = 1)
    (ht : ∀ x, f (r x) = ∏ v ∈ s, ψ v (x v)) :
    ProductFactors T F V c ρ g a (∫ z, f z ∂peyreMeasure pX M r hμ) :=
  ⟨Ω,e,lU,lX,raw,_,_,hX,hraw,hw,hpX,peyre_test_integral hμ pX hr hf hM hm h1 ht⟩

end Manin
