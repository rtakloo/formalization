import HilbertSpectralSums

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [MeasurableSpace (mellinClass F)]

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    (s : Set (AdeleRing (𝓞 F) F)) (dm : Measure (mellinClass F))
    (l : InfinitePlace F → ℕ) (I : Finset ι) (φ : ι → TraceQuotient F → ℂ)
    (Z : ι → ℂ)

/-- Select the common F65 scalar on each line, extending by zero off the packet. -/
theorem spectralSelection
    (pair : ∀ i ∈ I, ∃! r : ℂ,
      (∫ x in s, conj (ψ x) * φ i (traceAxis E τ L x) ∂μ) = r * (spectralExp F : ℂ) ∧
      (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = r * (spectralGamma l : ℂ) * Z i) :
    ∃! ρ : ι → ℂ,
      (∀ i ∉ I, ρ i = 0) ∧
      (∀ i ∈ I, (∫ x in s, conj (ψ x) * φ i (traceAxis E τ L x) ∂μ) =
        ρ i * (spectralExp F : ℂ)) ∧
      (∀ i ∈ I, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) =
        ρ i * (spectralGamma l : ℂ) * Z i) := by
  let ρ := fun i => if hi : i ∈ I then (pair i hi).choose else 0
  have hin (i : ι) (hi : i ∈ I) : ρ i = (pair i hi).choose := dif_pos hi
  refine ⟨ρ,⟨fun i hi => dif_neg hi,?_,?_⟩,?_⟩
  · intro i hi
    rw [hin i hi]
    exact (pair i hi).choose_spec.1.1
  · intro i hi
    rw [hin i hi]
    exact (pair i hi).choose_spec.1.2
  · intro r hr
    funext i
    by_cases hi : i ∈ I
    · rw [hin i hi]
      exact (pair i hi).choose_spec.2 _ ⟨hr.2.1 i hi,hr.2.2 i hi⟩
    rw [hr.1 i hi]
    simp [ρ,hi]

end QuadraticTwists.Hilbert.Hecke
