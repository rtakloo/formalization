import Manin.OpenProbability
import Manin.PolynomialCharts

/-! §6. Identify a geometric measure on a compactification from its pullback
to the group and a separate proof that its boundary has measure zero. -/

namespace Manin

open MeasureTheory Set
open scoped NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {η : X → Y} {μ : Measure X} {ν : Measure Y} {a : ℝ≥0}

theorem orbit_eq_of_restrict (hη : MeasurableEmbedding η) (hz : ν (range η)ᶜ = 0)
    (hr : ν.restrict (range η) = (a • μ.map η).restrict (range η)) :
    ν = a • μ.map η := by
  have hz' := openProbability_null_of_range μ a hη.measurable hη.measurableSet_range
    (fun x => mem_range_self x)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz),
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz')] at hr

theorem orbit_eq_of_comap (hη : MeasurableEmbedding η) (hz : ν (range η)ᶜ = 0)
    (hc : ν.comap η = a • μ) : ν = a • μ.map η := by
  calc
    ν = ν.restrict (range η) := (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)).symm
    _ = (ν.comap η).map η := (hη.map_comap ν).symm
    _ = a • μ.map η := by rw [hc, Measure.map_smul]

theorem orbit_probability_eq_of_comap (hη : MeasurableEmbedding η) (hz : ν (range η)ᶜ = 0)
    (hc : ν.comap η = a • μ) (ha : 0 < a) :
    peyreProbability ν = (peyreProbability μ).map η := by
  rw [orbit_eq_of_comap hη hz hc, peyreProbability_openProbability_eq_map μ hη.measurable ha]

variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [BorelSpace Y]

theorem orbit_eq_iff_comap (hη : Topology.IsOpenEmbedding η) :
    ν = a • μ.map η ↔ ν (range η)ᶜ = 0 ∧ ν.comap η = a • μ := by
  constructor
  · rintro rfl
    refine ⟨openProbability_boundary_null μ a hη, ?_⟩
    rw [← Measure.map_smul, hη.measurableEmbedding.comap_map]
  · exact fun h => orbit_eq_of_comap hη.measurableEmbedding h.1 h.2

theorem orbit_eq_of_polynomial_charts [CompactSpace Y] {K : Type*}
    [NontriviallyNormedField K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K] (μK : Measure K) [μK.IsAddHaarMeasure]
    {ι : Type*} {U : ι → Set Y} {d : ι → ℕ} {p : ∀ i, Y → Fin (d i) → K}
    (hη : Topology.IsOpenEmbedding η) (hc : ν.comap η = a • μ)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (range η)ᶜ ⊆ ⋃ i, U i)
    (hmeas : ∀ i, AEMeasurable (p i) (ν.restrict (U i)))
    (hac : ∀ i, (ν.restrict (U i)).map (p i) ≪ Measure.pi (fun _ : Fin (d i) => μK))
    (hpoly : ∀ i, ∃ F : MvPolynomial (Fin (d i)) K, F ≠ 0 ∧
      ∀ x ∈ (range η)ᶜ ∩ U i, MvPolynomial.eval (p i x) F = 0) :
    ν = a • μ.map η :=
  orbit_eq_of_comap hη.measurableEmbedding
    (boundary_polynomial_charts_null μK hη.isOpen_range hopen hcover hmeas hac hpoly) hc

end Manin
