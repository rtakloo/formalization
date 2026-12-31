import Manin.SliceAdmissible
import Manin.SliceTranslate

/-! §6. Lift the central character and local invariance identities to
the Hilbert representation and integrate a continuous orbit on a tube. -/

namespace Manin

open MeasureTheory ProbabilityTheory

variable {X G C ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {π : Measure X} [IsFiniteMeasure π] [Group G]
    (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)) {T : G → C(X,X)}
    (hr : ∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)} {v : ι}
    {f : C(X,ℂ)} {g : G} {θ : ℂ}

include hr

theorem tube_pullback_phase (hf : ∀ z x, f (R z x) = χ z * f x)
    (hg : ∃ z, (∀ x, T g x = R z x) ∧ χ z = θ) :
    B g (ContinuousMap.toLp 2 π ℂ f) = θ • ContinuousMap.toLp 2 π ℂ f := by
  obtain ⟨z, hz, rfl⟩ := hg
  have he : f.comp (T g) = χ z • f := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.comp_apply, hz, hf, ContinuousMap.smul_apply, smul_eq_mul]
  rw [hr, he, map_smul]

theorem tube_pullback_level (hl : sliceLevel L v f) (hg : ⇑(T g) ∈ L v) :
    B g (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ f := by
  have he : f.comp (T g) = f := ContinuousMap.ext (hl _ hg)
  rw [hr, he]

variable [TopologicalSpace G] (hT : Continuous (fun p : G × X => T p.1 p.2))

include hT

theorem continuous_tube_pullback (f : C(X,ℂ)) :
    Continuous (fun g => B g (ContinuousMap.toLp 2 π ℂ f)) := by
  have hc : Continuous (fun t => f.comp (T t)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp hT)
  simp only [hr]
  exact (ContinuousMap.toLp 2 π ℂ).continuous.comp hc

theorem integrable_tube_pullback [MeasurableSpace G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] {U : Set G}
    (hc : IsCompact U) (ho : IsOpen U) (hn : U.Nonempty) (f : C(X,ℂ)) :
    Integrable (fun t => B t (ContinuousMap.toLp 2 π ℂ f)) (cond μ U) := by
  have hi (σ : Measure G) [IsProbabilityMeasure σ] :
      Integrable (fun t => B t (ContinuousMap.toLp 2 π ℂ f)) σ :=
    integrable_unitary_orbit B σ (continuous_tube_pullback B hr hT f)
  letI := slice_probability_of_compact_open μ hc ho hn
  exact hi (cond μ U)

end Manin
