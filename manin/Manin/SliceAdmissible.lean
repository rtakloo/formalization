import Manin.SliceContinuous

/-! Proposition 6.1, step 2. Preserve a central character and the levels
at unused places under a translated slice average. -/

namespace Manin

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {X Z ι : Type*} [TopologicalSpace X]

/-- Invariance under the specified local transformations at a place. -/
def sliceLevel (L : ι → Set (X → X)) (i : ι) (f : C(X,ℂ)) : Prop :=
  ∀ U ∈ L i, ∀ x, f (U x) = f x

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A continuous representative in the character space with all unused levels. -/
def admissible (π : Measure X) [IsFiniteMeasure π] (R : Z → X → X)
    (χ : Z → ℂ) (Q : ι → C(X,ℂ) → Prop) (bad S : Finset ι) (w : Lp ℂ 2 π) : Prop :=
  ∃ f : C(X,ℂ), w = ContinuousMap.toLp 2 π ℂ f ∧
    (∀ z x, f (R z x) = χ z * f x) ∧ ∀ i ∉ bad, i ∉ S → Q i f

variable {π : Measure X} [IsFiniteMeasure π] {R : Z → X → X}
    {χ : Z → ℂ} {Q : ι → C(X,ℂ) → Prop} {bad S S' : Finset ι}
    {w : Lp ℂ 2 π} {v : ι} {L : ι → Set (X → X)}

theorem admissible_phase (hw : admissible π R χ Q bad S w) :
    ∃ f : C(X,ℂ), w = ContinuousMap.toLp 2 π ℂ f ∧ ∀ z x, f (R z x) = χ z * f x := by
  obtain ⟨f, he, hp, _⟩ := hw
  exact ⟨f, he, hp⟩

theorem admissible_level (hw : admissible π R χ Q bad S w) (hb : v ∉ bad) (hv : v ∉ S) :
    ∃ f : C(X,ℂ), w = ContinuousMap.toLp 2 π ℂ f ∧
      (∀ z x, f (R z x) = χ z * f x) ∧ Q v f := by
  obtain ⟨f, he, hp, hq⟩ := hw
  exact ⟨f, he, hp, hq v hb hv⟩

theorem admissible_mono (h : S ⊆ S') (hw : admissible π R χ Q bad S w) :
    admissible π R χ Q bad S' w := by
  obtain ⟨f, he, hp, hq⟩ := hw
  exact ⟨f, he, hp, fun i hi hi' => hq i hi (fun hmem => hi' (h hmem))⟩

theorem admissible_insert (v : ι) (hw : admissible π R χ Q bad S w) :
    admissible π R χ Q bad (insert v S) w :=
  admissible_mono (Finset.subset_insert v S) hw

theorem admissible_zero (hzero : ∀ i, Q i 0) :
    admissible π R χ Q bad S 0 :=
  ⟨0, (map_zero _).symm, by simp, fun i _ _ => hzero i⟩

theorem admissible_level_zero :
    admissible π R χ (sliceLevel L) bad S 0 :=
  admissible_zero (fun _ _ _ _ => rfl)

/-- This applies in particular to the next central subgroup. -/
theorem admissible_phase_kernel [π.IsOpenPosMeasure] (hw : admissible π R χ Q bad S w)
    {z : Z} (hz : χ z = 1) (x : X) :
    sliceRep π w (R z x) = sliceRep π w x := by
  obtain ⟨f, rfl, hp⟩ := admissible_phase hw
  rw [sliceRep_toLp, hp, hz, one_mul]

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [OpensMeasurableSpace G]
    (A : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)) {T : G → C(X,X)}
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t f, A t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (μ : Measure G) (D : Set G) [IsFiniteMeasure (cond μ D)] (g : G)

include hT hr

/-- Pass from preservation by each pullback to preservation by the average,
using the pointwise equations defining the unused levels. -/
theorem admissible_average (hw : admissible π R χ Q bad S w)
    (hphase : ∀ f : C(X,ℂ), (∀ z x, f (R z x) = χ z * f x) →
      ∀ t z x, f (T t (R z x)) = χ z * f (T t x))
    (hother : ∀ i ∉ bad, i ≠ v → ∀ f, Q i f → ∀ t, Q i (f.comp (T t)))
    (hQ : ∀ i f, Q i f ↔ sliceLevel L i f) :
    admissible π R χ Q bad (insert v S) (A g⁻¹ (∫ t, A t w ∂cond μ D)) := by
  obtain ⟨f, rfl, hp, hq⟩ := hw
  let F := fun t => f.comp (T (g⁻¹ * t))
  have hi : Integrable F (cond μ D) := integrable_slice_pullback f hT g _
  refine ⟨∫ t, F t ∂cond μ D, ?_, ?_, ?_⟩
  · rw [translated_orbit_average]
    exact toLp_average π hi (fun t => hr (g⁻¹ * t) f)
  · intro z x
    rw [ContinuousMap.integral_apply hi, ContinuousMap.integral_apply hi, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => hphase f hp (g⁻¹ * t) z x)
  · intro i hb hs
    rw [hQ]
    intro U hU x
    rw [ContinuousMap.integral_apply hi, ContinuousMap.integral_apply hi]
    have hne : i ≠ v := fun h => hs (Finset.mem_insert.mpr (Or.inl h))
    have his : i ∉ S := fun h => hs (Finset.mem_insert_of_mem h)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact (hQ i _).mp (hother i hb hne f (hq i hb his) (g⁻¹ * t)) U hU x

/-- Conjugation preserving the central character and commutation at other places
suffice. No invariance at the place of averaging is imposed on the output. -/
theorem admissible_slice_average (hw : admissible π R χ (sliceLevel L) bad S w)
    (hphase : ∀ t z x, ∃ z', χ z' = χ z ∧ T t (R z x) = R z' (T t x))
    (hcomm : ∀ i ∉ bad, i ≠ v → ∀ U ∈ L i, ∀ t x, T t (U x) = U (T t x)) :
    admissible π R χ (sliceLevel L) bad (insert v S) (A g⁻¹ (∫ t, A t w ∂cond μ D)) := by
  refine admissible_average A hT hr μ D g hw ?_ ?_ (L := L) (fun _ _ => Iff.rfl)
  · intro f hp t z x
    obtain ⟨z', he, hc⟩ := hphase t z x
    rw [hc, hp, he]
  · intro i hb hne f hf t U hU x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hcomm i hb hne U hU t x, hf U hU]

end Manin
