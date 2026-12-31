import Manin.NilMean
import Manin.NilRecovery

/-! Corollary 6.4, weak limit for continuous complex tests. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped NNReal

variable {D W X G : Type*} [MeasurableSpace D] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] [Preorder W] {ν : Measure D} {u : D → W}
    {ψ : W → ℂ} {dw : Measure W} [IsFiniteMeasureOnCompacts dw] {M : ℝ≥0}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {x : D → X}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)] [∀ v, TopologicalSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)] {y : D → (∀ v, Y v)}

theorem nil_mean_of_centralActions {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u)
    (hb : VolumeBoxBound ν u) (hv : UntwistedLimit ν y u (M • Measure.infinitePi m) dw)
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (hph : ∀ f : W → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
      ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
        PhaseSlices m π x y (nilWindow ν u f) (R n) K)
    {K : X → ℂ} {φ : (∀ v, Y v) → ℂ} (hK : Continuous K) (hφ : Continuous φ) :
    Tendsto (fun t => ∫ g, K (x g) * (φ (y g) * ψ (u g - t)) ∂ν) atTop
      (𝓝 ((∫ a, φ a ∂(M • Measure.infinitePi m)) * (∫ w, ψ w ∂dw) *
        (∫ z, K z ∂π))) := by
  simp_rw [← mul_assoc]
  refine nil_mean_complex (F := fun g => K (x g) * φ (y g)) hc hs ?_
  intro f hf hfs hn
  constructor
  · intro t
    have hi := integrable_box_test hb hy hu hφ hf hfs t
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
    simp_rw [mul_assoc]
    exact hi.bdd_mul (hK.measurable.comp hx).aestronglyMeasurable
      ⟨C,fun g => hC _ (Set.mem_univ (x g))⟩
  · have ht := nil_mean_nonneg V Level m R q hx hy hu hb hv htrans hlast hR
      hlev hact hf hfs hn (hph f hf hfs hn) hK hφ
    simpa only [← mul_assoc] using ht

end Manin
