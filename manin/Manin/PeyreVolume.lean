import Manin.PeyreTests
import Manin.CoordinateWeights
import Manin.AdelicVolume

/-! Proposition 3.1, unramified case. The boundary integral is deduced
from a presentation by normalized local measures. The product models
take scalar coefficients expressed only in terms of local integrals. -/

namespace Manin
open MeasureTheory Set
open scoped NNReal

variable {Ω : Type} {X : Ω → Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, TopologicalSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    (hμ : ∀ v, μ v ≠ 0) {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {e : Z → ℂ}
    {r : (∀ v, X v) → Z} {M pX : ℝ≥0} (p : ∀ v, C(Z, X v))

/-- One finite set can accommodate the coordinates of the test and
those of the unramified evaluation. -/
theorem peyre_coordinate_integral [∀ v, BorelSpace (X v)] (pX : ℝ≥0)
    (hr : Measurable r) (hp : ∀ v x, p v (r x) = x v)
    (hM : HasProd (fun v => (μ v).real univ) (M : ℝ))
    {t : Finset Ω} {g : ∀ v, X v → ℂ}
    (hg : ∀ v ∈ t, Measurable (g v)) (he : ∀ z, e z = ∏ v ∈ t, g v (p v z))
    {f : C(Z, ℂ)} (hf : f ∈ coordinateProducts p) :
    ∃ s : Finset Ω, ∃ ψ : ∀ v, X v → ℂ, (∀ v ∈ s, Measurable (ψ v)) ∧
      (∀ v ∉ s, ∀ y, ψ v y = 1) ∧ (∀ x, f (r x) * e (r x) = ∏ v ∈ s, ψ v (x v)) ∧
      (∫ z, f z * e z ∂peyreMeasure pX M r hμ) =
        (pX : ℂ) * ∏' v, ∫ y, ψ v y ∂μ v := by
  have hm : Measurable e := by
    rw [funext he]
    exact Finset.measurable_prod _ fun v hv => (hg v hv).comp (p v).continuous.measurable
  obtain ⟨s,ψ,hψ,h1,ht⟩ := exists_coordinate_weights p r hp hg he hf
  exact ⟨s,ψ,hψ,h1,ht,peyre_test_integral hμ pX hr (f.continuous.measurable.mul hm)
    hM hψ h1 ht⟩

variable {K : Type} [Field K] [NumberField K]
    {I : Type} [Fintype I] [DecidableEq I] (T : Type) [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {Y : Type*} [MeasurableSpace Y] [CompactSpace Z]
    [∀ v, CompactSpace (X v)] [∀ v, T2Space (X v)]
    {ν : Measure Y} {u : Y → I → ℝ} {χ : Y → ℂ} {ξ : Y → Z}

/-- All residue tags are trivial, but the local factors at the exceptional
places may still contain the evaluation of the unramified class. -/
theorem volume_of_peyre_models (hp : ∀ x y, x ≠ y → ∃ v, p v x ≠ p v y)
    (hr : Measurable r) (hM : HasProd (fun v => (μ v).real univ) (M : ℝ))
    (hu : Measurable u) (hχ : Measurable χ) (hn : ∀ y, ‖χ y‖ ≤ 1)
    (hξ : Measurable ξ) (he : Measurable e) (hbound : ∀ a, ‖e a‖ ≤ 1)
    (h : ∀ f ∈ coordinateProducts p, ∃ s : Finset Ω, ∃ ψ : ∀ v, X v → ℂ,
      (∀ v ∈ s, Measurable (ψ v)) ∧ (∀ v ∉ s, ∀ y, ψ v y = 1) ∧
      (∀ x, f (r x) * e (r x) = ∏ v ∈ s, ψ v (x v)) ∧
      ProductModel (K := K) T F (0 : ℤ →+ (I → ℤ)) 0 ν u
        (fun y => f (ξ y) * χ y) ((pX : ℂ) * ∏' v, ∫ y, ψ v y ∂μ v)) :
    VolumeBoxBound ν u ∧ BoundaryVolumeLimit ν ξ u χ (peyreMeasure pX M r hμ) e
      volume univ := by
  letI := finite_peyreMeasure hμ pX M r
  have hmem : (0 : ℤ) ∈ (⊤ : AddSubgroup ℤ) := AddSubgroup.mem_top _
  refine adelicVolume_of_productModels (K := K) (B := ⊤) (d := (0 : ℤ →+ (I → ℤ)))
    (α := 0) T F p hp (fun _ => by simp) (fun h => (h hmem).elim) hu hχ hn hξ he hbound
    (fun h => (h hmem).elim) ?_
  intro f hf
  obtain ⟨s,ψ,hψ,h1,ht,hm⟩ := h f hf
  rw [peyre_test_integral hμ pX hr (f.continuous.measurable.mul he) hM hψ h1 ht]
  exact hm

end Manin
