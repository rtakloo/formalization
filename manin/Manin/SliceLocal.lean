import Manin.SliceAdmissible
import Manin.UnipotentAverage

/-! Proposition 6.1. Choose the operators independently at each allowed
place and preserve the exact set of unused local levels. -/
namespace Manin
open MeasureTheory
open scoped Classical

variable {ι X Z D J : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {ν : J → Measure D}
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι} {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {K : C(X,ℂ)}

/-- The single-place operator works simultaneously for all translates.
Only the selected coordinate of a family enters the split identity. -/
def SliceAt (π : Measure X) [IsProbabilityMeasure π] (x : D → X) (y : D → (∀ v, Y v))
    (ν : J → Measure D) (R : Z → X → X) (χ : Z → ℂ) (L : ι → Set (X → X))
    (bad : Finset ι) (ρ : ℝ) (v : ι) (U : Set (Y v)) : Prop :=
  ∃ B : Y v → Lp ℂ 2 π → Lp ℂ 2 π, IsLocallyConstant B ∧
    (∀ S : Finset ι, v ∉ S → ∀ w, admissible π R χ (sliceLevel L) bad S w → ∀ a,
      admissible π R χ (sliceLevel L) bad (insert v S) (B a w) ∧
      (a ∈ U → ‖B a w‖ ≤ ρ * ‖w‖) ∧ (a ∉ U → ‖B a w‖ ≤ ‖w‖)) ∧
    ∀ A : ∀ i, Y i → Lp ℂ 2 π → Lp ℂ 2 π, A v = B → ∀ t,
      SliceSplit (ν t) x y (fun w => ⇑(sliceRep π w)) A
        (admissible π R χ (sliceLevel L) bad) v

theorem phaseSlices_of_local (m : ∀ v, Measure (Y v))
    (hm : ∀ v, MeasurableSet (Ω v)) (hdiv : ¬ Summable (fun v => (m v).real (Ω v)))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hχ : ∀ g, ‖χ g‖ = 1) (hne : ∃ g, χ g ≠ 1)
    (hK : ∀ z w, K (R z w) = χ z * K w) (hl : ∀ i ∉ bad, sliceLevel L i K)
    (hs : ∀ v ∉ bad, SliceAt π x y ν R χ L bad ρ v (Ω v)) :
    PhaseSlices m π x y ν R K := by
  unfold SliceAt at hs
  choose! A hc hstep hsplit using hs
  refine ⟨χ,Ω,ρ,bad,A,admissible π R χ (sliceLevel L) bad,hm,hdiv,hρ,hρ₁,
    ⟨K,rfl,hK,fun i hi _ => hl i hi⟩,hc,hstep,hχ,hne,
    fun _ _ hw => admissible_phase hw,fun t v hv => hsplit v hv A rfl t⟩

end Manin
