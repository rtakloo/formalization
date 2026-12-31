import Manin.BigMean
import Manin.BigBallPhase
import Manin.BigScalarLaw

/-! Proposition 11.2. Use the actual finite marginals on the local groups
and the split tube data to deduce the two-test limit on the compact quotient.
The quotient and the closures of the local fibers have different test spaces. -/
namespace Manin
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

variable {ι X : Type*} {D : Type} [MeasurableSpace D]
    {O : ι → Type} {Y : ι → Type*}
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)] [∀ v, IsTopologicalGroup (O v)]
    [∀ v, SecondCountableTopology (O v)] [∀ v, MeasurableSpace (O v)]
    [∀ v, BorelSpace (O v)] [∀ v, MeasurableMul (O v)]
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)] [∀ v, BorelSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {dg : Measure D} {H : D → ℝ} {x : D → X} {r : ∀ v, D → O v}
    {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {Z T : ℕ → Type*} [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (T n)] [∀ n, TopologicalSpace (T n)] [∀ n, IsTopologicalGroup (T n)]
    [∀ n, CompactSpace (T n)] [∀ n, T2Space (T n)] [∀ n, SecondCountableTopology (T n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* T n) {d : ℕ}
    {L : ι → Set (X → X)}

theorem big_ball_mean [∀ v, IsFiniteMeasure (μ v)]
    (hm : ∀ v, μ v ≠ 0) (hη : ∀ v, IsOpenEmbedding (η v))
    (hH : Measurable H) (hr : ∀ v, Measurable (r v)) (hx : Measurable x)
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (ht : ∀ n < d, ∀ f ∈ phaseCharacters (T n), (∃ z, conj (f (q n z)) ≠ 1) →
      NilSplitTubes dg π x (fun g v => η v (r v g)) H (R n)
        (fun z => conj (f (q n z))) L μ η)
    (hw : ∀ s : Finset ι, Tendsto (fun B : ℝ =>
      bigWeakMeasure ((ProbabilityTheory.cond dg {g | H g ≤ B}).map (fun g (i : s) => r i g)))
      atTop (𝓝 (bigWeakMeasure (Measure.pi (fun i : s => ProbabilityTheory.cond (μ i) univ))))) :
    BigLocalMean (fun v => (peyreProbability (μ v)).map (η v)) dg π x
      (fun g v => η v (r v g)) H := by
  let P := fun v => peyreProbability (μ v)
  letI : ∀ v, IsProbabilityMeasure (P v) := fun v => peyreProbability_isProbabilityMeasure (hm v)
  let e : ∀ v, C(O v,Y v) := fun v => ⟨η v,(hη v).continuous⟩
  let m := fun v => (P v).map (η v)
  letI : ∀ v, IsProbabilityMeasure (m v) :=
    fun v => isProbabilityMeasure_map (hη v).continuous.measurable.aemeasurable
  refine big_mean_of_stages m V Level R q hx
    (measurable_pi_lambda _ fun v => (hη v).continuous.measurable.comp (hr v))
    htrans hlast hR hlev hact ?_ (big_scalar_of_marginals P hr e hw)
  exact fun n hn _ hK => big_ball_phase_of_tubes m (fun _ => rfl) hη hH hL hK (ht n hn)

end Manin
