import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! §6. Transport the last digit shift from a coordinate chart to a
residue cell, requiring the inverse identity only almost everywhere. -/

namespace Manin
open MeasureTheory

variable {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {ν : Measure A} {μ : Measure D} {c : A → D} {L : D → A} {s : A → A}
    {S : Set A} {T U : Set D}

theorem chart_transport (hc : Measurable c) (hL : Measurable L)
    (h : ν.map c = μ) (hleft : ∀ᵐ a ∂ν, L (c a) = a)
    (hs : MeasurePreserving s ν ν) : MeasurePreserving (c ∘ s ∘ L) μ μ := by
  have hi : MeasurePreserving L μ ν := by
    refine ⟨hL, ?_⟩
    rw [← h, Measure.map_map hL hc,
      Measure.map_congr (show L ∘ c =ᵐ[ν] id from hleft), Measure.map_id]
  exact (show MeasurePreserving c ν μ from ⟨hc, h⟩).comp (hs.comp hi)

theorem chart_map_restrict (hc : Measurable c) (h : ν.map c = μ)
    (hT : MeasurableSet T) (he : c ⁻¹' T =ᵐ[ν] S) :
    (ν.restrict S).map c = μ.restrict T := by
  rw [← h, Measure.restrict_map hc hT, Measure.restrict_congr_set he]

theorem chart_map_restrict_subset (hc : Measurable c) (h : ν.map c = μ.restrict U)
    (hT : MeasurableSet T) (htu : T ⊆ U) (he : c ⁻¹' T =ᵐ[ν] S) :
    (ν.restrict S).map c = μ.restrict T :=
  (chart_map_restrict hc h hT he).trans (Measure.restrict_restrict_of_subset htu)

theorem chart_transport_subset (hc : Measurable c) (hL : Measurable L)
    (h : ν.map c = μ.restrict U) (hleft : ∀ᵐ a ∂ν, L (c a) = a)
    (hT : MeasurableSet T) (htu : T ⊆ U) (he : c ⁻¹' T =ᵐ[ν] S)
    (hs : MeasurePreserving s (ν.restrict S) (ν.restrict S)) :
    MeasurePreserving (c ∘ s ∘ L) (μ.restrict T) (μ.restrict T) :=
  chart_transport hc hL (chart_map_restrict_subset hc h hT htu he)
    (ae_restrict_of_ae hleft) hs

end Manin
