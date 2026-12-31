import Manin.NilGlobal
import Manin.NilApplication
import Manin.NilVolume

/-! Corollary 6.4, both conclusions on a compact quotient.
The scalar volume and one-place hypotheses are explicit. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped NNReal

variable {D W X G : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [MeasurableSpace D] [BorelSpace D] [MeasurableMul D]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
    [MeasurableSpace W] [BorelSpace W] [Preorder W] {ν : Measure D} {u : D → W}
    {ψ : W → ℂ} {dw : Measure W} [IsFiniteMeasureOnCompacts dw] {M : ℝ≥0}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {x : D → X}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)] [∀ v, TopologicalSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [BorelSpace (∀ v, Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)] {y : D → (∀ v, Y v)}
    {Γ : Subgroup D} [Countable Γ] [DiscreteTopology Γ] [MeasurableSMul Γ D]
    {dg : Measure D} [dg.IsMulLeftInvariant] [SMulInvariantMeasure Γ D dg]
    [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure] {s : Set D}
    {T : CountingData Γ (∀ v, Y v) W} {κ : W →L[ℝ] ℝ}
    {act : D × (∀ v, Y v) → (∀ v, Y v)} {φ : (∀ v, Y v) → ℂ}

theorem nil_mean_and_uniform {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}
    (hH : GroupHeight T κ u y)
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))
    (hΓ : IsClosed (Γ : Set D)) (hp : IsOpenMap x) (hx : Continuous x)
    (hs : Function.Surjective x) (hinv : ∀ (γ : Γ) g, x (γ • g) = x g)
    (hfiber : ∀ g g', x g = x g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map x)
    (ha : Continuous act) (h1 : ∀ z, act (1,z) = z)
    (he : ∀ g h, y (g*h) = act (h, y g))
    (hb : VolumeBoxBound ν u) (hv : UntwistedLimit ν y u (M • Measure.infinitePi m) dw)
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hph : ∀ f : W → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
      ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
        PhaseSlices m π x y (nilWindow ν u f) (R n) K)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∀ K : C(X,ℂ), Tendsto (fun t => ∫ g, K (x g) * groupWeight κ u y φ ψ t g ∂dg) atTop
      (𝓝 ((∫ a, φ a ∂(M • Measure.infinitePi m)) * (∫ w, ψ w ∂dw) *
        (∫ z, K z ∂π)))) ∧
    TendstoUniformly (fun t g => ∑' γ : Γ, groupWeight κ u y φ ψ t ((γ : D) * g))
      (fun _ => (∫ a, φ a ∂(M • Measure.infinitePi m)) * ∫ w, ψ w ∂dw) atTop := by
  have hw (K : C(X,ℂ)) := (nil_mean_of_centralActions V Level m R q hx.measurable
    hH.continuous.measurable (continuous_groupHeight hH).measurable hb hv htrans
    hlast hR hlev hact hψ hk hph K.continuous hφ).congr'
      (Eventually.of_forall fun t => nil_groupWeight_integral hH hν (fun g => K (x g)) φ ψ t)
  exact ⟨hw,nil_uniform_groupWeight hH (nil_box_of_volume hH hν hΓ hb) hΓ hp hx hs hinv
    hfiber hd hπ ha h1 he hφ hψ hk hw⟩

end Manin
