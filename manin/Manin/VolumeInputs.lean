import Manin.AdelicVolume

/-! Proposition 3.1 for the zero class, in the form needed in §4.
The trivial residue map makes the analytic vanishing premise vacuous. -/

namespace Manin
open MeasureTheory

variable {K : Type} [Field K] [NumberField K]
    {I : Type} [Fintype I] [DecidableEq I] (T : Type) [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {Y : Type*} [MeasurableSpace Y]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {ν : Measure Y} {u : Y → I → ℝ}
    {ξ : Y → Z} {ω : Measure Z} [IsFiniteMeasure ω]
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]

theorem volumeInputs_of_productModels (p : ∀ i, C(Z, X i))
    (hp : ∀ x y, x ≠ y → ∃ i, p i x ≠ p i y)
    (hu : Measurable u) (hξ : Measurable ξ)
    (h : ∀ f ∈ coordinateProducts p, ProductModel (K := K) T F (0 : ℤ →+ (I → ℤ)) 0 ν u
      (fun y => f (ξ y)) (∫ a, f a ∂ω)) :
    VolumeBoxBound ν u ∧ UntwistedLimit ν ξ u ω volume := by
  have htest : ∀ f ∈ coordinateProducts p, ProductModel (K := K) T F (0 : ℤ →+ (I → ℤ)) 0 ν u
      (fun y => f (ξ y) * 1) (∫ a, f a * 1 ∂ω) := by simpa only [mul_one] using h
  have hmem : (0 : ℤ) ∈ (⊤ : AddSubgroup ℤ) := AddSubgroup.mem_top _
  obtain ⟨hb,hl⟩ := adelicVolume_of_productModels (B := ⊤) (K := K)
    (χ := fun _ => 1) (e := fun _ => 1) T F p hp
    (fun _ => by simp) (fun h => (h hmem).elim) hu measurable_const
    (fun _ => norm_one.le) hξ measurable_const (fun _ => norm_one.le)
    (fun h => (h hmem).elim) htest
  exact ⟨hb,untwistedLimit_of_boundary hl⟩

end Manin
