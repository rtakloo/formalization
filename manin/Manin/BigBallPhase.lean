import Manin.BigBallSlice
import Manin.NilSplitTubes

/-! Proposition 11.2. The active split places supply the operators for
the conditional height-ball laws. The remaining places use the identity
operator, since each conditional law is finite even for a null ball. -/

namespace Manin
open MeasureTheory Filter Topology Asymptotics Set
open scoped ComplexConjugate Classical

variable {ι X Z : Type*} {D : Type} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {dg : Measure D} {H : D → ℝ}
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)} {K : C(X,ℂ)}
    {bad : Finset ι} {Ω : ∀ v, Set (Y v)} {ρ : ℝ}
    {P : Set ι} {Q : Set ℕ} {q N ω : ι → ℝ} {d : ℕ}

theorem big_ball_phases_of_split (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    (hm : ∀ v, MeasurableSet (Ω v)) (hoff : ∀ v ∉ P, Ω v = ∅)
    (hd : 1 ≤ d) (hdiv : ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹))
    (hplace : ∀ᶠ p : Q in cofinite, ∃ v : P, q v = (p.val : ℝ))
    (hq : Tendsto (fun v : P => q v) cofinite atTop)
    (hω : (fun v : P => ω v - 1) =O[cofinite] (fun v : P => (q v)⁻¹))
    (hN : (fun v : P => N v - q v ^ (d - 1)) =O[cofinite]
      (fun v : P => q v ^ (d - 1) * Real.sqrt (q v)⁻¹))
    (hpart : ∀ᶠ v : P in cofinite, ∃ S ⊆ Ω v, (m v).real S =
      N v * (q v - 1) / (q v ^ (d + 1) * ω v))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hχ : ∀ g, ‖χ g‖ = 1) (hne : ∃ g, χ g ≠ 1)
    (hK : ∀ z w, K (R z w) = χ z * K w) (hl : ∀ i ∉ bad, sliceLevel L i K)
    (hs : ∀ v ∈ P, v ∉ bad →
      SliceAt π x y (fun B : ℝ => ProbabilityTheory.cond dg {g | H g ≤ B})
        R χ L bad ρ v (Ω v)) :
    PhaseSlices m π x y (fun B : ℝ => ProbabilityTheory.cond dg {g | H g ≤ B}) R K := by
  have hdv := slice_divergence_of_split_contact m Ω hd
    (split_norm_reciprocals_not_summable hdiv hplace) hq hω hN hpart
  refine phaseSlices_of_local m hm hdv hρ hρ₁ hχ hne hK hl ?_
  intro v hv
  by_cases h : v ∈ P
  · exact hs v h hv
  · rw [hoff v h]
    exact sliceAt_empty v

variable {T A G : Type*} {O : ι → Type}
    [∀ v, BorelSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)] [∀ v, IsTopologicalGroup (O v)]
    [∀ v, SecondCountableTopology (O v)] [∀ v, MeasurableSpace (O v)]
    [∀ v, BorelSpace (O v)] [∀ v, MeasurableMul (O v)] [π.IsOpenPosMeasure]
    {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)}
    [Group T] [TopologicalSpace T] [Group G] {V : G → X → X} {Level : Subgroup G → Prop}
    {B : A → X → X} {p : Z → T}

theorem big_ball_phase_of_tubes (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    (hm : ∀ v, m v = (peyreProbability (μ v)).map (η v))
    (hη : ∀ v, IsOpenEmbedding (η v)) (hH : Measurable H)
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (hK : K ∈ centralGenerators R B V Level p)
    (ht : ∀ f ∈ phaseCharacters T, (∃ z, conj (f (p z)) ≠ 1) →
      NilSplitTubes dg π x y H R (fun z => conj (f (p z))) L μ η) :
    PhaseSlices m π x y (fun B : ℝ => ProbabilityTheory.cond dg {g | H g ≤ B}) R K := by
  obtain ⟨f,hf,hχ,hne,hk,b,hl⟩ := sliceLevel_of_centralGenerator hL hK
  obtain ⟨P,Q,d,q,N,U,ρ,c,hden,hd,hp,hq,hω,hN,hpart,hU,hoff,hρ,hρ',htube⟩ := ht f hf hne
  let Ω := fun v => η v '' U v
  have hmass : ∀ᶠ v : P in cofinite, ∃ S ⊆ Ω v, (m v).real S =
      N v * (q v - 1) / (q v ^ (d + 1) * (μ v).real univ) := by
    filter_upwards [hpart] with v hv
    obtain ⟨S,hs,hS,he⟩ := hv
    refine ⟨η v '' S,image_mono hs,?_⟩
    rw [hm,map_measureReal_apply (hη v).continuous.measurable
      ((hη v).measurableEmbedding.measurableSet_image' hS),
      preimage_image_eq _ (hη v).injective,peyreProbability,
      cond_real_tube_subset hS (subset_univ _),he,div_div]
  refine big_ball_phases_of_split (bad := b ∪ c) (ω := fun v => (μ v).real univ) (Ω := Ω)
    m (fun v => (hη v).measurableEmbedding.measurableSet_image' (hU v))
    (fun v hv => by simp [Ω,hoff v hv]) hd hden
    hp hq hω hN hmass hρ hρ' hχ hne hk
    (fun i hi => hl i (fun h => hi (Finset.mem_union_left _ h))) ?_
  intro v hv hv'
  have hvc : v ∉ c := fun h => hv' (Finset.mem_union_right _ h)
  obtain ⟨Z',mZ,σ,τ,z,T',A',hs,hs',hh,hd',hm',hco,ho,huc,hy,hyη,hT,hr,hact,hphase,hcomm,hsq⟩ :=
    htube v hv hvc
  exact big_slice_of_tube hH (hη v) hv' hρ
    ⟨Z',mZ,σ,τ,z,T',A',hs,hs',hh,hd',hm',hco,ho,huc,hy,hyη,hT,hr,hact,hphase,
      fun i hi => hcomm i (fun h => hi (Finset.mem_union_right _ h)),hsq⟩

end Manin
