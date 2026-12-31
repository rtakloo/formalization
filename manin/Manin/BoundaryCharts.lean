import Manin.PeyreScale

/-! Section 6. Null boundaries from charts carrying the full local measure,
and transfer to the normalized local probabilities. -/

namespace Manin

open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {B : Set X}

/-- The chart hypothesis concerns the whole chart, including its boundary points.
The chart map need only be measurable almost everywhere on that chart. -/
theorem boundary_chart_null {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {U : Set X} {p : X → E} {N : Set E}
    (hmeas : AEMeasurable p (ν.restrict U)) (hac : (ν.restrict U).map p ≪ μ)
    (hmaps : MapsTo p (B ∩ U) N) (hnull : μ N = 0) :
    ν (B ∩ U) = 0 := by
  have hz : ν.restrict U (p ⁻¹' N) = 0 :=
    Measure.preimage_null_of_map_null hmeas (hac hnull)
  have hsub : B ∩ U ⊆ (p ⁻¹' N) ∩ U := fun _ hx => ⟨hmaps hx, hx.2⟩
  exact measure_mono_null hsub
    (le_zero_iff.mp ((Measure.le_restrict_apply U (p ⁻¹' N)).trans_eq hz))

variable {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {μ : ∀ i, Measure (E i)} {U : ι → Set X} {p : ∀ i, X → E i} {N : ∀ i, Set (E i)}

/-- Countably many charts suffice, in particular a finite family. -/
theorem boundary_countable_charts_null [Countable ι] (hcover : B ⊆ ⋃ i, U i)
    (hmeas : ∀ i, AEMeasurable (p i) (ν.restrict (U i)))
    (hac : ∀ i, (ν.restrict (U i)).map (p i) ≪ μ i)
    (hmaps : ∀ i, MapsTo (p i) (B ∩ U i) (N i)) (hnull : ∀ i, μ i (N i) = 0) :
    ν B = 0 := by
  have hz : ν (⋃ i, B ∩ U i) = 0 :=
    measure_iUnion_null fun i => boundary_chart_null (hmeas i) (hac i) (hmaps i) (hnull i)
  refine measure_mono_null (fun x hx => ?_) hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

/-- Compactness removes any countability requirement on an open chart cover. -/
theorem boundary_compact_charts_null [TopologicalSpace X] (hB : IsCompact B)
    (hopen : ∀ i, IsOpen (U i)) (hcover : B ⊆ ⋃ i, U i)
    (hmeas : ∀ i, AEMeasurable (p i) (ν.restrict (U i)))
    (hac : ∀ i, (ν.restrict (U i)).map (p i) ≪ μ i)
    (hmaps : ∀ i, MapsTo (p i) (B ∩ U i) (N i)) (hnull : ∀ i, μ i (N i) = 0) :
    ν B = 0 := by
  obtain ⟨s, hs⟩ := hB.elim_finite_subcover U hopen hcover
  have hz : ν (⋃ i ∈ (s : Set ι), B ∩ U i) = 0 :=
    (measure_biUnion_null_iff s.finite_toSet.countable).mpr fun i _ =>
      boundary_chart_null (hmeas i) (hac i) (hmaps i) (hnull i)
  refine measure_mono_null (fun x hx => ?_) hz
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion₂.mpr ⟨i, hi, hx, hxi⟩

/-- Domination by an orbit pushforward on the full space rules out any extra
boundary mass. The orbit itself need only be measurable. -/
theorem boundary_null_of_orbit_map {G : Type*} [MeasurableSpace G] {dg : Measure G}
    {q : G → X} {O : Set X} (hO : MeasurableSet O) (hq : AEMeasurable q dg)
    (hr : ∀ᵐ g ∂dg, q g ∈ O) (hac : ν ≪ dg.map q) :
    ν Oᶜ = 0 := by
  apply hac
  rw [Measure.map_apply_of_aemeasurable hq hO.compl]
  exact ae_iff.mp hr

theorem boundary_null_of_full_pushforward {G : Type*} [MeasurableSpace G] {dg : Measure G}
    {q : G → X} {O : Set X} (hO : MeasurableSet O) (hq : Measurable q)
    (hr : ∀ g, q g ∈ O) (he : ν = dg.map q) :
    ν Oᶜ = 0 :=
  boundary_null_of_orbit_map hO hq.aemeasurable (Eventually.of_forall hr) he.absolutelyContinuous

theorem peyreProbability_null (hz : ν B = 0) : peyreProbability ν B = 0 := by
  rw [peyreProbability, ProbabilityTheory.cond, Measure.restrict_univ,
    Measure.smul_apply, hz, smul_zero]

end Manin
