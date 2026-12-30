import Manin.AdelicMean
import Manin.BrauerVolumes

/-! The (H) and (G) comparison data of §§1–4. The boundary chart for
the adelic comparison and the chart for the anticanonical slice need
not be the same. They use the same lattice measure. -/

namespace Manin

open Filter MeasureTheory Set

variable {P A E B Y Z : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [Fintype B] [AddCommGroup B] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : ℕ}

/-- The explicit input for the adelic mean. Y denotes the restricted
product of the open orbit, Z the space of lifted character coordinates,
and the finite group B represents the unramified Brauer classes.
The arithmetic construction of the data is a separate obligation. -/
structure AdelicData (D : CountingData P A (E →L[ℝ] ℝ)) (C : Set E)
    (dt : Measure (E →L[ℝ] ℝ)) (ω : Measure A) (ev : B → A → ℂ)
    (Y Z : Type*) [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (r : ℕ) where
  evals : BrauerEvaluations ev
  card : D.beta = (Fintype.card B : ℝ)
  ambient_finite : IsFiniteMeasure ω
  restricted : D.omega = ω.restrict (brauerSet ev)
  chart : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin r → ℝ) × Z)
  boundary : Fin r → E
  coordinate : ∀ t j, (chart t).1 j = t (boundary j)
  effective : ∀ j, boundary j ∈ C ∧ boundary j ≠ 0
  index : ℝ
  index_pos : 0 < index
  dw : Measure (Fin r → ℝ)
  da : Measure Z
  haar_dw : dw.IsAddHaarMeasure
  haar_da : da.IsAddHaarMeasure
  lattice : dt.map chart = (ENNReal.ofReal index)⁻¹ • dw.prod da
  ν : Measure Y
  ξ : Y → A
  u : Y → (Fin r → ℝ)
  measurable_ξ : Measurable ξ
  measurable_u : Measurable u
  bounded : VolumeBoxBound ν u
  volume : UntwistedLimit ν ξ u ω dw

variable {D : CountingData P A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {ev : B → A → ℂ} (H : AdelicData D C dt ω ev Y Z r)

noncomputable def comparisonMean :=
  adelicMean H.chart D H.index (brauerSet ev) H.ν H.ξ H.u H.da

include H in
theorem beta_pos_of_adelicData : 0 < D.beta := by
  rw [H.card]
  exact brauer_card_pos B

include H in
theorem clopen_of_adelicData : IsClopen (brauerSet ev) :=
  isClopen_brauerSet H.evals.zero H.evals.add H.evals.continuous

variable [BorelSpace Z] [OpensMeasurableSpace A]

theorem comparisonMean_bound [CompactSpace A] {φ : A → ℂ} {g : (E →L[ℝ] ℝ) → ℝ}
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖comparisonMean H φ g t‖ ≤ M := by
  letI := H.haar_da
  exact adelicMean_bound H.chart D H.index (brauerSet ev) H.bounded
    H.measurable_ξ H.measurable_u hφ hg hc

/-- Each boundary class escapes on this filter. The underlying volume
limit requires only these boundary coordinates to escape. -/
theorem meanLimit_of_adelicData [BorelSpace (E →L[ℝ] ℝ)] [FiniteDimensional ℝ Z] :
    MeanLimit D dt (deepFilter C) id (comparisonMean H) := by
  letI := H.haar_dw
  letI := H.haar_da
  exact meanLimit_of_untwisted H.chart H.index_pos H.lattice H.measurable_ξ
    (clopen_of_adelicData H) H.restricted H.volume
    (tendsto_boundary_atTop H.chart H.coordinate H.effective)

end Manin
