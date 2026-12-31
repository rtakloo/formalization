import Manin.CylinderTests
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Conclusion of (S) after Proposition 9.2. Sum the restricted limits
over the measurable rectangles of the Brauer set. Every sample lies in
their union, so no extra term arises on its complement. -/

namespace Manin
open MeasureTheory Set Filter Topology

variable {I J D Y : Type*} [Fintype I] [MeasurableSpace D] [MeasurableSpace Y]
    {B : Set Y} {U : I → Set Y} {y : D → Y} {ν : J → Measure D} {ω : Measure Y}
    {φ : Y → ℂ} {l : Filter J} {c : ℂ}

theorem relative_sum {F : D → ℂ} (hB : B = ⋃ i, U i)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (hm : ∀ i, MeasurableSet (U i))
    (hy : Measurable y) (hmem : ∀ d, y d ∈ B) (hF : ∀ t, Integrable F (ν t))
    (hφ : Integrable φ ω)
    (hlim : ∀ i, Tendsto (fun t => ∫ d in y ⁻¹' U i, F d ∂ν t) l
      (𝓝 (c * ∫ z in U i, φ z ∂ω))) :
    Tendsto (fun t => ∫ d, F d ∂ν t) l (𝓝 (c * ∫ z in B, φ z ∂ω)) := by
  have hcover : (⋃ i, y ⁻¹' U i) = Set.univ := by
    rw [← Set.preimage_iUnion, ← hB]
    exact Set.eq_univ_of_forall hmem
  have hdis : Pairwise (fun i j => Disjoint (y ⁻¹' U i) (y ⁻¹' U j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun d hi hj =>
      Set.disjoint_left.mp (hd hij) (show y d ∈ U i from hi) hj
  have hmeas (i : I) : MeasurableSet (y ⁻¹' U i) := (hm i).preimage hy
  have hsum (t : J) : (∫ d, F d ∂ν t) = ∑ i, ∫ d in y ⁻¹' U i, F d ∂ν t := by
    simpa only [hcover, Measure.restrict_univ] using
      integral_fintype_iUnion hmeas hdis (fun _ => (hF t).integrableOn)
  rw [hB, integral_fintype_iUnion hm hd (fun _ => hφ.integrableOn), Finset.mul_sum]
  exact (tendsto_finset_sum Finset.univ (fun i _ => hlim i)).congr'
    (Eventually.of_forall fun t => (hsum t).symm)

theorem relative_product_sum {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    [CompactSpace Y] [∀ t, IsFiniteMeasure (ν t)] [IsFiniteMeasure ω]
    {x : D → X} {K : X → ℂ} (hB : B = ⋃ i, U i)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (hm : ∀ i, MeasurableSet (U i))
    (hx : Measurable x) (hy : Measurable y) (hmem : ∀ d, y d ∈ B)
    (hK : Continuous K) (hφ : Continuous φ)
    (hlim : ∀ i, Tendsto (fun t => ∫ d in y ⁻¹' U i, K (x d) * φ (y d) ∂ν t) l
      (𝓝 (c * ∫ z in U i, φ z ∂ω))) :
    Tendsto (fun t => ∫ d, K (x d) * φ (y d) ∂ν t) l (𝓝 (c * ∫ z in B, φ z ∂ω)) :=
  relative_sum hB hd hm hy hmem
    (fun t => integrable_cylinder_product (ν t) hx hy hK hφ hφ.measurable)
    (hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hlim

end Manin
