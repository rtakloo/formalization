import Manin.NilTubeAt
import Manin.NilPhases
import Manin.SliceLevel
import Manin.OrbitMass
import Manin.NilPrimeSet

/-! §6. Pass from the split component of a pole to the phase hypothesis.
The tube and operator estimates are independent of the translating window. -/
namespace Manin
open MeasureTheory Filter Topology Asymptotics Set
open scoped NNReal ComplexConjugate Classical

variable {ι X Z W H A G : Type*} {D : Type} {Y : ι → Type*} {O : ι → Type}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)] [∀ v, BorelSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)] [∀ v, IsTopologicalGroup (O v)]
    [∀ v, SecondCountableTopology (O v)] [∀ v, MeasurableSpace (O v)]
    [∀ v, BorelSpace (O v)] [∀ v, MeasurableMul (O v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {x : D → X} {y : D → (∀ v, Y v)} {ν dg : Measure D}
    {R : Z → X → X} {L : ι → Set (X → X)} {K : C(X,ℂ)}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] {u : D → W}
    {κ : W →L[ℝ] ℝ} {ψ : W → ℝ} {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)}
    [Group H] [TopologicalSpace H] [Group G] {V : G → X → X} {Level : Subgroup G → Prop}
    {B : A → X → X} {p : Z → H} {a : ι → ℝ≥0}

/-- For a given character, select split primes, tubes and a single contraction
factor. Only a subset of the tube is needed for the lower mass bound. -/
def NilSplitTubes (dg : Measure D) (π : Measure X) [IsProbabilityMeasure π]
    (x : D → X) (y : D → (∀ v, Y v)) (u : D → W) (R : Z → X → X)
    (χ : Z → ℂ) (L : ι → Set (X → X)) (μ : ∀ v, Measure (O v)) (η : ∀ v, O v → Y v) : Prop :=
  ∃ (P : Set ι) (Q : Set ℕ) (d : ℕ) (q N : ι → ℝ) (U : ∀ v, Set (O v))
    (ρ : ℝ) (bad : Finset ι),
    NilPrimeSet Q ∧ 1 ≤ d ∧ (∀ᶠ r : Q in cofinite, ∃ v : P, q v = (r.val : ℝ)) ∧
    Tendsto (fun v : P => q v) cofinite atTop ∧
    (fun v : P => (μ v).real univ - 1) =O[cofinite] (fun v : P => (q v)⁻¹) ∧
    (fun v : P => N v - q v ^ (d - 1)) =O[cofinite]
      (fun v : P => q v ^ (d - 1) * Real.sqrt (q v)⁻¹) ∧
    (∀ᶠ v : P in cofinite, ∃ S ⊆ U v, MeasurableSet S ∧
      (μ v).real S = N v * (q v - 1) / q v ^ (d + 1)) ∧
    (∀ v, MeasurableSet (U v)) ∧ (∀ v ∉ P, U v = ∅) ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ v ∈ P, v ∉ bad → NilTubeAt dg π x y u R χ L bad ρ v (η v) (U v)

theorem nil_phase_of_tubes
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    (hm : ∀ v, m v = peyreProbability (a v • (μ v).map (η v)))
    (ha : ∀ v, 0 < a v) (hη : ∀ v, IsOpenEmbedding (η v))
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))
    (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) (hn : ∀ w, 0 ≤ ψ w)
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (hK : K ∈ centralGenerators R B V Level p)
    (ht : ∀ f ∈ phaseCharacters H, (∃ z, conj (f (p z)) ≠ 1) →
      NilSplitTubes dg π x y u R (fun z => conj (f (p z))) L μ η) :
    PhaseSlices m π x y (nilWindow ν u ψ) R K := by
  obtain ⟨f,hf,hχ,hne,hk',b,hl⟩ := sliceLevel_of_centralGenerator hL hK
  obtain ⟨P,Q,d,q,N,U,ρ,c,hden,hd,hp,hq,hω,hN,hpart,hU,hoff,hρ,hρ',htube⟩ := ht f hf hne
  let Ω := fun v => η v '' U v
  have hmass : ∀ᶠ v : P in cofinite, ∃ S ⊆ Ω v, (m v).real S =
      N v * (q v - 1) / (q v ^ (d + 1) * (μ v).real univ) := by
    filter_upwards [hpart] with v hv
    obtain ⟨S,hs,hS,he⟩ := hv
    refine ⟨η v '' S,image_mono hs,?_⟩
    rw [hm]
    exact orbit_mass_of_raw (μ v) (hη v) (ha v) hS he
  refine nil_phases_of_split (bad := b ∪ c) (ω := fun v => (μ v).real univ) (Ω := Ω)
    m hb hu hc hk (fun v => (hη v).measurableEmbedding.measurableSet_image' (hU v))
    (fun v hv => by simp [Ω,hoff v hv]) hd (nil_reciprocals_of_prime_set hden)
    hp hq hω hN hmass hρ hρ' hχ hne hk'
    (fun i hi => hl i (fun h => hi (Finset.mem_union_left _ h))) ?_
  intro v hv hv'
  have hvc : v ∉ c := fun h => hv' (Finset.mem_union_right _ h)
  obtain ⟨Z',mZ,σ,τ,z,T,A',hs,hs',hh,hd',hm',hco,ho,huc,hy,hyη,hT,hr,hact,hphase,hcomm,hsq⟩ :=
    htube v hv hvc
  exact sliceAt_of_nilTubeAt hν hu hc hn (hη v) hv' hρ
    ⟨Z',mZ,σ,τ,z,T,A',hs,hs',hh,hd',hm',hco,ho,huc,hy,hyη,hT,hr,hact,hphase,
      fun i hi => hcomm i (fun h => hi (Finset.mem_union_right _ h)),hsq⟩

end Manin
