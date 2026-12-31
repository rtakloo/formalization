import Manin.RelativeAverage
import Manin.RelativeSum

/-! Conclusion in (S). A finite disjoint partition of the Brauer set
gives the two-test limit for the complete sampled measure. -/
namespace Manin

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

variable {ι X D W G : Type*} {Y : ι → Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] [NormedAddCommGroup W] [MeasurableSpace W]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, MeasurableSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    [∀ v, OpensMeasurableSpace (Y v)] [∀ v, (m v).IsOpenPosMeasure]
    {I : Type*} [Fintype I] (S : Finset ι) (C : I → ∀ v, Set (Y v)) {β b : ℝ≥0}
    {ω : Measure (∀ v, Y v)} {B : Set (∀ v, Y v)}
    {ν : Measure D} {dw : Measure W} {x : D → X}
    {y : D → ∀ v, Y v} {u : D → W} {ψ : W → ℝ} {l : Filter W}
    {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}

theorem relative_join
    (hω : ω = b • Measure.infinitePi m)
    (hB : B = ⋃ i, Set.pi univ (C i)) (hd : Pairwise fun i j =>
      Disjoint (Set.pi univ (C i)) (Set.pi univ (C j)))
    (hC : ∀ i v, IsClopen (C i v) ∧ (C i v).Nonempty)
    (hS : ∀ i v, v ∉ S → C i v = univ) (hmem : ∀ g, y g ∈ B)
    (hx : Measurable x) (hy : Measurable y) (hn : ∀ w, 0 ≤ ψ w)
    (hfin : ∀ t, IsFiniteMeasure (nilWindow ν u ψ t))
    (hv : ∀ φ : (∀ v, Y v) → ℂ, Continuous φ →
      Tendsto (fun t => ∫ g, φ (y g) ∂nilWindow ν u ψ t) l
        (𝓝 ((∫ z, φ z ∂(β • ω.restrict B)) * ((∫ w, ψ w ∂dw : ℝ) : ℂ))))
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hph : ∀ i, ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
      PhaseSlices (fun v => ProbabilityTheory.cond (m v) (C i v)) π x y
        (nilWindow (ν.restrict (y ⁻¹' Set.pi univ (C i))) u ψ) (R n) K)
    {K : X → ℂ} {φ : (∀ v, Y v) → ℂ} (hK : Continuous K) (hφ : Continuous φ) :
    Tendsto (fun t => ∫ g, K (x g) * φ (y g) ∂nilWindow ν u ψ t) l
      (𝓝 ((((β : ℝ) : ℂ) * (∫ w, K w ∂π) * ((∫ w, ψ w ∂dw : ℝ) : ℂ)) *
        ∫ z in B, φ z ∂ω)) := by
  have hcl (i : I) : IsClopen (Set.pi univ (C i)) := by
    rw [relative_rectangle_pi S (C i) (hS i)]
    exact ⟨isClosed_set_pi (fun v _ => (hC i v).1.isClosed),
      isOpen_set_pi S.finite_toSet (fun v _ => (hC i v).1.isOpen)⟩
  haveI : IsFiniteMeasure ω := by rw [hω]; infer_instance
  letI : ∀ t, IsFiniteMeasure (nilWindow ν u ψ t) := hfin
  refine relative_product_sum hB hd (fun i => (hcl i).isClosed.measurableSet)
    hx hy hmem hK hφ ?_
  intro i
  have hi : Set.pi univ (C i) ⊆ B := hB.symm ▸ subset_iUnion (fun j => Set.pi univ (C j)) i
  exact relative_average V Level m S (C i) R q hω hi
    (fun v => (hC i v).1.isOpen.measurableSet) (hS i)
    (fun v => (hC i v).1.isOpen.measure_pos (m v) (hC i v).2)
    (hcl i) hx hy hn hfin hv htrans hlast hR hlev hact (hph i) hK hφ

end Manin
