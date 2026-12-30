import Manin.ProductModel
import Manin.VolumeDensity

/-! Proposition 3.1. Pass from a family of field models for product tests
to the continuous-test limit on a fixed adelic space. -/

namespace Manin
open MeasureTheory Filter Topology IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {I : Type} [Fintype I] [DecidableEq I] (T : Type) [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {Y : Type*} [MeasurableSpace Y]
    {A : Type*} [AddCommGroup A] {G : I → Type*} [∀ j, AddCommGroup (G j)]
    {d : A →+ (∀ j, G j)} {α : A} {B : AddSubgroup A}
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {ν : Measure Y} {u : Y → I → ℝ}
    {χ : Y → ℂ} {ξ : Y → Z} {e : Z → ℂ} {ω : Measure Z} [IsFiniteMeasure ω]
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]

/-- Each product may use its own exceptional set. For a class outside
the kernel use e = 0. The zero case needs no Artin integral comparison. -/
theorem adelicVolume_of_productModels (p : ∀ i, C(Z, X i))
    (hp : ∀ x y, x ≠ y → ∃ i, p i x ≠ p i y)
    (hker : ∀ x, x ∈ B ↔ d x = 0) (hta : α ∉ B → SimplePoleTauberian)
    (hu : Measurable u) (hχ : Measurable χ) (hn : ∀ y, ‖χ y‖ ≤ 1)
    (hξ : Measurable ξ) (he : Measurable e) (hbound : ∀ a, ‖e a‖ ≤ 1)
    (hz : α ∉ B → ∀ z, e z = 0)
    (h : ∀ f ∈ coordinateProducts p, ProductModel (K := K) T F d α ν u
      (fun y => f (ξ y) * χ y) (∫ a, f a * e a ∂ω)) :
    VolumeBoxBound ν u ∧ BoundaryVolumeLimit ν ξ u χ ω e volume Set.univ := by
  have hm (f : C(Z, ℂ)) : Measurable (fun y => f (ξ y) * χ y) :=
    (f.continuous.measurable.comp hξ).mul hχ
  have htest (f : C(Z, ℂ)) (hf : f ∈ coordinateProducts p) :=
    volume_of_productModel (K := K) T F hker hta hu (hm f) (h f hf)
  have hb := (htest _ (coordinateProducts_one p)).1
  refine ⟨hb, boundaryVolumeLimit_of_products p hp hb hu hχ hn hξ he hbound ?_⟩
  intro f hf ψ hc hk
  have ht := (htest f hf).2 ψ hc hk
  by_cases hα : α ∈ B
  · rw [Set.indicator_of_mem (show α ∈ B.carrier from hα)] at ht
    exact ht
  · rw [Set.indicator_of_not_mem (show α ∉ B.carrier from hα), zero_mul] at ht
    simpa only [hz hα, mul_zero, integral_zero, zero_mul] using ht

end Manin
