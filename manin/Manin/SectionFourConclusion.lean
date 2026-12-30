import Manin.Chart
import Manin.JointLimit
import Manin.Motion

/-! Last passage of §4 for the smoothing route in (H) and (G).
This statement does not prove the vague limit (4.8), realize the local
metric ratios, or identify the arithmetic data. -/

namespace Manin

open MeasureTheory Set Filter

variable {P A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)]
    {D : CountingData P A (E →L[ℝ] ℝ)} {a : E} {C : Set E}

/-- A positive slice mass rules out the degenerate evaluating class. -/
theorem class_ne_zero_of_sliceSupport (hσ : SliceSupport D C a) (hα : 0 < D.alpha) :
    a ≠ 0 := by
  have hne : D.sigma univ ≠ 0 := by
    intro hz
    simp [CountingData.alpha, measureReal_def, hz] at hα
  obtain ⟨t, _, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (p := fun v => v ∈ dualSlice C a) (by rw [Measure.restrict_univ]; exact hσ)
  have hta : t a = 1 := ht.2
  intro h
  simp [h] at hta

variable [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [OpensMeasurableSpace A] [Nonempty P]
    {K : Type*} [Monoid K] [TopologicalSpace K] [MeasurableSpace K]

/-- Conditional on localized convergence and the specified geometric inputs,
derive the second limit, both closures and the count. The smoothing law μ
is a probability measure carried on L. The measure ω is the ambient one. -/
theorem sectionFour_of_localizedMeasures
    (hdim : Module.finrank ℝ E = D.b) (ha : a ∈ interior C)
    (hs : TranslatedConeSupport D C) (hh : LogHeightPairing D a) (hσ : SliceSupport D C a)
    (hl : LocalizedMeasures D)
    {h : K → P → (E →L[ℝ] ℝ)} {orbit : K → P → A} (hr : LocalMetricRatios h orbit)
    (h1 : ∀ x, h 1 x = D.multiheight x)
    {μ : Measure K} [IsProbabilityMeasure μ] {L : Set K}
    (hL : IsCompact L) (hμ : ∀ᵐ k ∂μ, k ∈ L) (hm : SmoothedBound μ h (fun t => t a))
    {X S : Set A} {ω : Measure A} [Measure.IsOpenPosMeasure ω]
    (hω : D.omega = ω.restrict S) (hα : 0 < D.alpha) (hβ : 0 < D.beta)
    (hU : range D.adelic ⊆ X) (hX : X ⊆ S) (hS : IsClosed S) (ho : IsOpen S) :
    Formula5 D ∧ closure (range D.adelic) = closure X ∧ closure X = S ∧
    D.omega = ω.restrict (closure X) ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) := by
  obtain ⟨e, he⟩ := exists_dualChart hdim (class_ne_zero_of_sliceSupport hσ hα)
  obtain ⟨R, hu⟩ := motion_of_ratios (D := D) hr h1 hL hμ
  exact jointLimit_of_chart e he hl ha hs hh hσ hu hm hω hα hβ hU hX hS ho

end Manin
