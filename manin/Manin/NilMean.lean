import Manin.NilScalar
import Manin.StageActions

/-! Corollary 6.4. Apply Proposition 6.1 to a nonnegative window. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped NNReal

variable {D W X G : Type*} [MeasurableSpace D] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] [Preorder W] {ν : Measure D} {u : D → W}
    {ψ : W → ℝ} {dw : Measure W} {M : ℝ≥0}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {x : D → X}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)] [∀ v, TopologicalSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)] {y : D → (∀ v, Y v)}

theorem nil_mean_nonneg {Z H : ℕ → Type*}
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
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) (hn : ∀ w, 0 ≤ ψ w)
    (hph : ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
      PhaseSlices m π x y (nilWindow ν u ψ) (R n) K)
    {K : X → ℂ} {φ : (∀ v, Y v) → ℂ} (hK : Continuous K) (hφ : Continuous φ) :
    Tendsto (fun t => ∫ g, K (x g) * (φ (y g) * (ψ (u g - t) : ℂ)) ∂ν) atTop
      (𝓝 ((∫ a, φ a ∂(M • Measure.infinitePi m)) * ((∫ w, ψ w ∂dw : ℝ) : ℂ) *
        (∫ z, K z ∂π))) := by
  letI : ∀ t, IsFiniteMeasure (nilWindow ν u ψ t) := nil_window_finite hb hu hc hs
  obtain ⟨hM,hsc⟩ := nil_scalar_of_volume m hu hc hs hn hv
  have ht := averaging_of_centralActions V Level m R q hx hy hM hsc htrans hlast
    hR hlev hact hph hK hφ
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  simp_rw [nil_window_integral hu hc hn, Complex.ofReal_mul, mul_assoc] at ht
  convert ht using 2
  ring

end Manin
