import Manin.RelativePhases
import Manin.RelativeRectangle

/-! Conclusion in (S). Select split places only after the nontrivial
character is known. Include both the support of the rectangle and
the exceptional levels of the representative. -/
namespace Manin
open MeasureTheory Filter Set
open scoped Classical ComplexConjugate

variable {ι X Z J : Type*} {D : Type} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {ν : J → Measure D}
    {R : Z → X → X} {L : ι → Set (X → X)} {K : C(X,ℂ)}

def RelativeFamily (ω : ∀ v, Measure (Y v)) (π : Measure X) [IsProbabilityMeasure π]
    (x : D → X) (y : D → (∀ v, Y v)) (ν : J → Measure D)
    (R : Z → X → X) (χ : Z → ℂ) (L : ι → Set (X → X)) (S : Finset ι) : Prop :=
  ∃ (P : Set ι) (Q : Set ℕ) (q : ι → ℝ) (Ω : ∀ v, Set (Y v)) (N : ℕ)
    (I : Type) (k : P → Type) (_ : ∀ v, Field (k v)) (_ : ∀ v, Fintype (k v))
    (_ : ∀ v, DecidableEq (k v)) (A : P → Type) (_ : ∀ v, Fintype (A v))
    (s : Finset I) (r d : ℕ) (n : I → Fin d → ℤ) (a : ∀ v, I → k v) (bad : Finset ι),
    S ⊆ bad ∧ 0 < N ∧ (∀ v, MeasurableSet (Ω v)) ∧ (∀ v ∉ P, Ω v = ∅) ∧
    (¬ Summable (fun p : Q => (p.val : ℝ)⁻¹)) ∧
    (∀ᶠ p : Q in cofinite, ∃ v : P, q v = (p.val : ℝ)) ∧
    Tendsto (fun v : P => q v) cofinite atTop ∧ Set.InjOn n (↑s : Set I) ∧
    (∀ᶠ v : P in cofinite,
      (Fintype.card (k v) : ℝ) = q v ∧ (∃ i ∈ s, a v i ≠ 0) ∧
      (3 : ℝ) / 4 * (q v) ^ r ≤ (Fintype.card (A v) : ℝ) ∧
      (ω v).real univ ≤ 2 ∧
      ∃ U : A v × {b : Fin d → (k v)ˣ // relativeLaurent s n (a v) b ≠ 0} → Set (Y v),
        Ω v = (⋃ i, U i) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        (∀ i, MeasurableSet (U i)) ∧ ∀ i, (ω v).real (U i) = 1 / (q v) ^ (r + d + 1)) ∧
    ∀ v ∈ P, v ∉ bad → SliceAt π x y ν R χ L bad (relativeRate N) v (Ω v)

variable {G H W : Type*} [Group G] [Group H] [TopologicalSpace H]
    {V : G → X → X} {Level : Subgroup G → Prop} {A : W → X → X}
    {p : Z → H} {S : Finset ι} {C : ∀ v, Set (Y v)}

theorem relative_central_phase [∀ t, IsFiniteMeasure (ν t)]
    (m ω : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)] [∀ v, IsFiniteMeasure (ω v)]
    (hm : ∀ v, m v = peyreProbability (ω v)) (hS : ∀ v ∉ S, C v = univ)
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (hK : K ∈ centralGenerators R A V Level p)
    (ht : ∀ f ∈ phaseCharacters H, (∃ z, conj (f (p z)) ≠ 1) →
      ∀ b : Finset ι, S ⊆ b →
        RelativeFamily ω π x y ν R (fun z => conj (f (p z))) L b) :
    PhaseSlices (fun v => ProbabilityTheory.cond (m v) (C v)) π x y ν R K := by
  obtain ⟨f,hf,hχ,hne,hk,b,hb,hl⟩ := sliceLevel_of_centralGenerator_extend hL hK S
  obtain ⟨P,Q,q,Ω,N,I,k,_,_,_,A',_,s,r,d,n,a,bad,hsub,hN,hmeas,hoff,
    hdiv,hplace,hq,hn,hdata,hs⟩ := ht f hf hne b hb
  have hrect : ∀ᶠ v in cofinite, ProbabilityTheory.cond (m v) (C v) = peyreProbability (ω v) := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    exact (relative_rectangle_outside m S C hS v hv).trans (hm v)
  exact relative_phases _ ω hrect hmeas hoff hdiv hplace hq hn hdata hN hχ hne hk
    (fun i hi => hl i (fun h => hi (hsub h))) hs

end Manin
