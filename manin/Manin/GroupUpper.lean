import Manin.GroupAverage
import Manin.SmallBumps
import Manin.FromProducts

/-! Lemma 4.2, case (G). Transfer a Haar volume estimate to the rational
points. No limit of translates or positivity of the slice mass is needed. -/

namespace Manin

open Set Filter MeasureTheory Topology

variable {P K A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)] {C : Set E} {a : E}

/-- The window bound concerns only the discrete heights. In the combined
compact-control lemma one can take the auxiliary measure to be zero and
then project out just this bound. -/
theorem windowSupport_of_translatedCone {D : CountingData P A (E →L[ℝ] ℝ)}
    (ha : a ∈ interior C) (hs : TranslatedConeSupport D C) (hh : LogHeightPairing D a) :
    WindowSupport D := by
  let D₀ : CountingData P A (E →L[ℝ] ℝ) := { D with sigma := 0, sigma_finite := inferInstance }
  have hσ : SliceSupport D₀ C a := by simp [SliceSupport, D₀]
  have hc := compactControl_of_translatedCone (D := D₀) ha hs hh hσ
  exact windowSupport_of_compactControl (D := D₀) hc

variable [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] [LocallyCompactSpace K]
    [TopologicalSpace A] [CompactSpace A] [BorelSpace (E →L[ℝ] ℝ)]
    {Γ : Subgroup K} [DiscreteTopology Γ] {D : CountingData Γ A (E →L[ℝ] ℝ)}
    {u : K → (E →L[ℝ] ℝ)} {ξ : K → A}
    (H : GroupHeight D (ContinuousLinearMap.apply ℝ ℝ a) u ξ)
    (dg : Measure K) [dg.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]
    {ν : Measure K} (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-(u g a)))))
    (hΓ : IsClosed (Γ : Set K)) (hb : VolumeBoxBound ν u)

include H hν hΓ hb in
/-- Select one normalized bump. The volume bound and the periodized
identity give the estimate on all rational points in any translated ball. -/
theorem boxMass_of_groupVolume : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r) := by
  obtain ⟨f, hf, hk, hn, _, hnorm⟩ := exists_normalized_bump dg (1 : K) univ_mem
  letI := isProbabilityMeasure_bumpMeasure hf hn hnorm
  have hμ := ae_mem_tsupport_bumpMeasure (dg := dg) hf
  have hm := smoothedBound_of_groupHeight H dg hf hn hk hν hΓ hb
  obtain ⟨R, hu⟩ := motion_of_ratios (D := D) H.ratios (groupHeight_one H) hk hμ
  intro r
  refine boxMass_of_smoothedBound (r := r) ?_
    (variation_of_logHeightPairing (a := a) H.pairing hu) hm
  intro t v hv
  rwa [Metric.mem_closedBall, dist_eq_norm] at hv

include H hν hΓ hb in
/-- Full inverse-height sums over translated balls and the count for
every B ≥ 2. The density and volume hypotheses refer to the group. -/
theorem upper_of_groupVolume (hdim : Module.finrank ℝ E = D.b) (ha : a ∈ interior C)
    (hne : a ≠ 0) (hs : TranslatedConeSupport D C) :
    (∀ r : ℝ, ∃ M : ℝ, ∀ t : E →L[ℝ] ℝ, ∃ m : ℝ, m ≤ M ∧
      HasSum (fun x => if ‖D.multiheight x - t‖ ≤ r then (D.height x)⁻¹ else 0) m) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ B : ℝ, 2 ≤ B → ((D.window B).card : ℝ) ≤ M * scale D.b B := by
  have hm := boxMass_of_groupVolume H dg hν hΓ hb
  refine ⟨fun r => hasSum_ball_mass H.pairing (hm r), ?_⟩
  have hw := windowSupport_of_translatedCone ha hs H.pairing
  obtain ⟨e, he⟩ := exists_dualChart hdim hne
  have hc := slabCover_of_chart e (fun x => (he _).trans (H.pairing x)) hw
  exact count_upper_of_boxes (hm _) hc hw

end Manin
