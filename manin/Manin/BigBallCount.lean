import Manin.BigBallMean
import Manin.BigPeriod
import Manin.BigVolumeLaw

/-! Proposition 11.2 for a fixed fiber. Supply the unweighted block
presentations of Proposition 11.1, the action and split tubes of §6,
and a compactification with the given null set at one place. -/
namespace Manin
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

variable {ι : Type} {X : Type*} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [LocallyCompactSpace D] [MeasurableSpace D] [BorelSpace D]
    {O : ι → Type} {Y : ι → Type*}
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
    {L : ι → Set (X → X)}

variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} {F : ↥(bigCritical ℓ κ) → Type} [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {ρ : ↥(bigCritical ℓ κ) → ℝ} {ζ : ↥(bigCritical ℓ κ) → ι → ℝ}
    {dx : ∀ i, Measure (O i)} [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)]
    {u : ∀ i, O i → J → ℝ} {w : D → J → ℝ}

theorem big_rational_of_blocks (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j)
    (hρ : ∀ j, 0 < ρ j) (hζ : ∀ j i, 0 < ζ j i)
    (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (hw : Measurable w) (hr : ∀ j, ∃ a : ℝ, ∀ g, a ≤ w g j)
    (hh : ∀ g, Real.log (H g) = ∑ j, ℓ j * w g j)
    (hu : ∀ i, Measurable (u i)) (hp : ∀ i, Measurable (r i))
    (hloc : ∀ i, BigExceptionalLaw ℓ κ (dx i) (u i))
    (hμ : ∀ i, μ i = bigBaseWeight ℓ κ (dx i) (u i))
    (hb : ∀ t, BigRawBlock ℓ κ F K A ρ ζ dx μ u dg w r t)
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
    (v : ι) [SecondCountableTopology (Y v)] {act : D × Y v → Y v}
    (ha : Continuous act) (he : ∀ g k, η v (r v (g*k)) = act (k,η v (r v g)))
    {W : ℝ → Finset Γ} (hW : ∀ B γ, γ ∈ W B ↔ H γ ≤ B)
    {E : Set (Y v)} (hE : IsClosed E) (hzero : μ v ((η v) ⁻¹' E) = 0)
    (keep : Γ → Prop) [DecidablePred keep] (hdel : ∀ γ : Γ, ¬ keep γ → η v (r v γ) ∈ E) :
    Tendsto (fun B => (((W B).filter keep).card : ℝ) / dg.real {g | H g ≤ B})
      atTop (𝓝 1) := by
  have h := big_volume_law hℓ hκ hρ hζ hH hm hw hr hh hu hp hloc hμ hb
  have h0 := (h ∅).1
  obtain ⟨_,hc,hV⟩ := big_coefficient_volume hℓ hκ hρ hζ h0
  letI : ∀ i, IsFiniteMeasure (μ i) := fun i => by rw [hμ]; exact (hloc i).finite
  have hn (i) : μ i ≠ 0 := by
    intro hz
    have hi : 0 < (μ i).real univ := h0.integral i
    simp [hz] at hi
  have hmean := big_ball_mean V Level R q hn hη hm hp hx.continuous.measurable
    htrans hlast hR hlev hact hL ht (fun s => (h s).2.2.2.2.2)
  haveI : IsProbabilityMeasure (peyreProbability (μ v)) :=
    peyreProbability_isProbabilityMeasure (hn v)
  haveI : IsProbabilityMeasure ((peyreProbability (μ v)).map (η v)) :=
    isProbabilityMeasure_map (hη v).continuous.measurable.aemeasurable
  refine big_rational_of_mean hΓ hx hfib hd hπ hmean v hH hmetric ha he hW hc hV
    hE ?_ keep hdel
  rw [Measure.map_apply (hη v).continuous.measurable hE.measurableSet,peyreProbability,
    ProbabilityTheory.cond,Measure.restrict_univ,Measure.smul_apply,hzero,smul_zero]

end Manin
