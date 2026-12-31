import Manin.RelativeDiverge
import Manin.RelativeRate
import Manin.SliceInactive
import Manin.SliceLevel

/-! Conclusion in (S). Conditioning on a rectangle alters finitely
many factors. The divergence and contraction use the same tubes. -/
namespace Manin
open MeasureTheory Filter Set
open scoped Classical ComplexConjugate

variable {ι X Z J : Type*} {D : Type} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {ν : J → Measure D} [∀ t, IsFiniteMeasure (ν t)]
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι} {Ω : ∀ v, Set (Y v)} {N : ℕ} {K : C(X,ℂ)}
    {P : Set ι} {Q : Set ℕ} {q : ι → ℝ}

theorem relative_phases (m ω : ∀ v, Measure (Y v)) [∀ v, IsFiniteMeasure (ω v)]
    (hrect : ∀ᶠ v in cofinite, m v = peyreProbability (ω v))
    (hm : ∀ v, MeasurableSet (Ω v)) (hoff : ∀ v ∉ P, Ω v = ∅)
    {I : Type*} {k : P → Type*} [∀ v, Field (k v)] [∀ v, Fintype (k v)]
    [∀ v, DecidableEq (k v)] {A : P → Type*} [∀ v, Fintype (A v)]
    {s : Finset I} {r d : ℕ} {n : I → Fin d → ℤ} {a : ∀ v, I → k v}
    (hdiv : ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹))
    (hplace : ∀ᶠ p : Q in cofinite, ∃ v : P, q v = (p.val : ℝ))
    (hq : Tendsto (fun v : P => q v) cofinite atTop)
    (hn : Set.InjOn n (↑s : Set I))
    (hdata : ∀ᶠ v : P in cofinite,
      (Fintype.card (k v) : ℝ) = q v ∧ (∃ i ∈ s, a v i ≠ 0) ∧
      (3 : ℝ) / 4 * (q v) ^ r ≤ (Fintype.card (A v) : ℝ) ∧
      (ω v).real univ ≤ 2 ∧
      ∃ U : A v × {b : Fin d → (k v)ˣ // relativeLaurent s n (a v) b ≠ 0} → Set (Y v),
        Ω v = (⋃ i, U i) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        (∀ i, MeasurableSet (U i)) ∧ ∀ i, (ω v).real (U i) = 1 / (q v) ^ (r + d + 1))
    (hN : 0 < N) (hχ : ∀ g, ‖χ g‖ = 1) (hne : ∃ g, χ g ≠ 1)
    (hK : ∀ z w, K (R z w) = χ z * K w) (hl : ∀ i ∉ bad, sliceLevel L i K)
    (hs : ∀ v ∈ P, v ∉ bad → SliceAt π x y ν R χ L bad (relativeRate N) v (Ω v)) :
    PhaseSlices m π x y ν R K := by
  have hdv := relative_split_divergence ω Ω hdiv hplace hq hn hdata
  have hd : ¬ Summable (fun v => (m v).real (Ω v)) := by
    intro h
    apply hdv
    apply h.congr_cofinite
    filter_upwards [hrect] with v hv
    rw [hv]
  obtain ⟨h₀,h₁,_⟩ := relative_rate hN
  refine phaseSlices_of_local m hm hd h₀.le h₁ hχ hne hK hl ?_
  intro v hv
  by_cases h : v ∈ P
  · exact hs v h hv
  · rw [hoff v h]
    exact sliceAt_empty v

end Manin
