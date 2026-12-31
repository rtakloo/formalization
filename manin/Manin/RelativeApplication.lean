import Manin.RelativeDecompose
import Manin.RelativeJoin
import Manin.RelativeWindow

/-! Conclusion in (S). Pass from the rational torus sum of Proposition
8.4 to the two-test average for nonnegative windows. -/
namespace Manin

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

variable {ι X W G : Type*} {A N : Type} [Group A] [MeasurableSpace A]
    {Γ : Subgroup A} [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace N] {dn : Measure N} [SFinite dn] {Y : ι → Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, MeasurableSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    [∀ v, OpensMeasurableSpace (Y v)] [∀ v, (m v).IsOpenPosMeasure]
    {h : Γ × N → ℝ} {β b : ℝ≥0}
    {ω : Measure (∀ v, Y v)} {B : Set (∀ v, Y v)}
    {ν : Measure (Γ × N)} {dw : Measure W} {x : Γ × N → X}
    {y : Γ × N → ∀ v, Y v} {u : Γ × N → W} {ψ : W → ℝ} {l : Filter W}
    {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}

theorem relative_application
    (hω : ω = b • Measure.infinitePi m)
    (hcl : IsClopen B) (hmem : ∀ g, y g ∈ B)
    (hν : ν = ((Measure.count : Measure Γ).prod dn).withDensity (fun z => ENNReal.ofReal (h z)))
    (hH : Measurable h) (hH₀ : ∀ z, 0 ≤ h z) (hu : Measurable u) (hc : Continuous ψ)
    (hx : Measurable x) (hy : Measurable y) (hn : ∀ w, 0 ≤ ψ w)
    (ht : ∀ φ : (∀ v, Y v) → ℂ, Continuous φ →
      TorusPartial Γ dn (torusOriginal h u y φ (fun w => (ψ w : ℂ))) l
        (((β : ℝ) : ℂ) * (∫ z in B, φ z ∂ω) * ∫ w, (ψ w : ℂ) ∂dw))
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hph : ∀ (S : Finset ι) (C : ∀ v, Set (Y v)),
      (∀ v, IsClopen (C v) ∧ (C v).Nonempty) → (∀ v ∉ S, C v = univ) →
      Set.pi univ C ⊆ B → ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
      PhaseSlices (fun v => ProbabilityTheory.cond (m v) (C v)) π x y
        (nilWindow (ν.restrict (y ⁻¹' Set.pi univ C)) u ψ) (R n) K)
    {K : X → ℂ} {φ : (∀ v, Y v) → ℂ} (hK : Continuous K) (hφ : Continuous φ) :
    Tendsto (fun t => ∫ g, K (x g) * φ (y g) ∂nilWindow ν u ψ t) l
      (𝓝 ((((β : ℝ) : ℂ) * (∫ w, K w ∂π) * ((∫ w, ψ w ∂dw : ℝ) : ℂ)) *
        ∫ z in B, φ z ∂ω)) := by
  obtain ⟨hfin,hv⟩ := relative_window hν hH hH₀ hu hy hc hn ht
  obtain ⟨S,I,hI,C,hC,hS,hd,hB⟩ := relative_decompose hcl
  exact relative_join V Level m S C R q hω hB hd hC hS hmem hx hy hn hfin hv
    htrans hlast hR hlev hact (fun i => hph S (C i) (hC i) (hS i)
      (by rw [hB]; exact subset_iUnion (fun j => Set.pi univ (C j)) i)) hK hφ

end Manin
