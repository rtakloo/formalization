import Manin.BigBallCount
import Manin.BigArithmeticLaw

/-! Proposition 11.2. Use the arithmetic place data of Proposition 11.1
for the fixed fiber, with its actual local measures and height. -/
namespace Manin
open MeasureTheory Filter Topology Set IsDedekindDomain
open scoped ComplexConjugate NumberField

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} (F : ↥(bigCritical ℓ κ) → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {α : ↥(bigCritical ℓ κ) → ℝ}
    {X : Type*} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [LocallyCompactSpace D] [MeasurableSpace D] [BorelSpace D]
    {O : NilPlace K A → Type} {Y : NilPlace K A → Type*}
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)] [∀ v, IsTopologicalGroup (O v)]
    [∀ v, SecondCountableTopology (O v)] [∀ v, MeasurableSpace (O v)]
    [∀ v, BorelSpace (O v)] [∀ v, MeasurableMul (O v)] [∀ v, LocallyCompactSpace (O v)] [∀ v, T2Space (O v)]
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)] [∀ v, BorelSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {Γ : Subgroup D} [Countable Γ] [DiscreteTopology Γ] [MeasurableSMul Γ D]
    {dg : Measure D} [IsFiniteMeasureOnCompacts dg] [SMulInvariantMeasure Γ D dg]
    [dg.IsMulLeftInvariant] [dg.IsOpenPosMeasure] {H : D → ℝ} {x : D → X} {r : ∀ v, D → O v}
    {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {Z T : ℕ → Type*} [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (T n)] [∀ n, TopologicalSpace (T n)] [∀ n, IsTopologicalGroup (T n)]
    [∀ n, CompactSpace (T n)] [∀ n, T2Space (T n)] [∀ n, SecondCountableTopology (T n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* T n) {d : ℕ}
    {L : NilPlace K A → Set (X → X)}

    {dx : ∀ i, Measure (O i)} [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)]
    {u : ∀ i, O i → J → ℝ} {w : D → J → ℝ}

theorem big_arithmetic_rational
    (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j)
    (hz : ∀ j, 2 ≤ Module.finrank ℚ (F j) → OrdinaryZetaPole (F j) (α j))
    (hc : ∀ j, 2 ≤ Module.finrank ℚ (F j) → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      GRSEstimate (primeModulus (F j) S) (α j))
    (f : BigPlaceData ℓ κ F dx μ u dg w H r)
    (hη : ∀ v, IsOpenEmbedding (η v))
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (ht : ∀ n < d, ∀ f ∈ phaseCharacters (T n), (∃ z, conj (f (q n z)) ≠ 1) →
      NilSplitTubes dg π x (fun g v => η v (r v g)) H (R n)
        (fun z => conj (f (q n z))) L μ η)
    {S : Set D} (hΓ : IsClosed (Γ : Set D)) (hx : IsQuotientMap x)
    (hfib : ∀ g g', x g = x g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ S dg) (hπ : π = (dg.restrict S).map x)
    {C : Type*} [TopologicalSpace C] [CompactSpace C] {orbit : D → C}
    (hmetric : LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => orbit g))
    (v : NilPlace K A) [SecondCountableTopology (Y v)] {act : D × Y v → Y v}
    (ha : Continuous act) (he : ∀ g k, η v (r v (g*k)) = act (k,η v (r v g)))
    {W : ℝ → Finset Γ} (hW : ∀ B γ, γ ∈ W B ↔ H γ ≤ B)
    {E : Set (Y v)} (hE : IsClosed E) (hzero : μ v ((η v) ⁻¹' E) = 0)
    (keep : Γ → Prop) [DecidablePred keep] (hdel : ∀ γ : Γ, ¬ keep γ → η v (r v γ) ∈ E) :
    Tendsto (fun B => (((W B).filter keep).card : ℝ) / dg.real {g | H g ≤ B})
      atTop (𝓝 1) := by
  letI := countable_heightOneSpectrum K
  exact big_rational_of_blocks V Level R q hℓ hκ
    (fun j => big_residue_pos (hz j)) (fun j => big_place_zeta_pos (F j))
    f.pos f.meas f.vector f.lower f.height f.localMeas f.coord f.localLaw f.tilt
    (big_arithmetic_blocks F hz hc f) hη htrans hlast hR hlev hact hL ht hΓ hx hfib hd hπ
    hmetric v ha he hW hE hzero keep hdel

end Manin
