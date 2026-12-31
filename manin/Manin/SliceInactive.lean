import Manin.SliceLocal

/-! Proposition 6.1. Inactive places require no geometric slicing data. -/

namespace Manin

open MeasureTheory
open scoped Classical

variable {ι X Z J E : Type*} {D : Type} {Y : ι → Type*}
    [MeasurableSpace D] {x : D → X} {y : D → (∀ v, Y v)}

/-- Identity operators use the chart D × Unit with empty averaging set. -/
theorem sliceSplit_id {ν : Measure D} [IsFiniteMeasure ν] {eval : E → X → ℂ}
    {A : ∀ i, Y i → E → E} {P : Finset ι → E → Prop} {v : ι}
    (hA : A v = fun _ => id) : SliceSplit ν x y eval A P v := by
  refine ⟨D, Unit, inferInstance, inferInstance, ν, Measure.dirac (),
    (fun z _ => z), (fun _ _ => 1), (fun _ => ∅), inferInstance, inferInstance,
    ?_, fun _ => MeasurableSet.empty, fun _ => measure_ne_top _ _,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  · intro F hF
    constructor
    · simpa only [one_mul, mul_one] using
        hF.mul_prod (integrable_const (μ := Measure.dirac ()) (1 : ℂ))
    · simp only [one_mul, integral_fun_fst F, measureReal_univ_eq_one, one_smul]
  · intro S _ e _ z g
    refine ⟨fun _ => ?_, fun h => (Set.not_mem_empty g h).elim⟩
    rw [hA]
    rfl

variable [∀ v, TopologicalSpace (Y v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {ν : J → Measure D}
    [∀ t, IsFiniteMeasure (ν t)] {R : Z → X → X} {χ : Z → ℂ}
    {L : ι → Set (X → X)} {bad : Finset ι} {ρ : ℝ}

/-- An inactive place can be retained with empty event and identity operator. -/
theorem sliceAt_empty (v : ι) : SliceAt π x y ν R χ L bad ρ v ∅ := by
  refine ⟨fun _ => id, IsLocallyConstant.const _, ?_, fun _ hA _ => sliceSplit_id hA⟩
  intro S _ w hw a
  exact ⟨admissible_insert v hw, fun h => (Set.not_mem_empty a h).elim, fun _ => le_rfl⟩

end Manin
