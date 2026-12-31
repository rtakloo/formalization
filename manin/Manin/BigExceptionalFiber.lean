import Manin.BigExceptional

/-! §10. Continuous boundary norms on a compact model provide the
coordinate lower bounds for both the full open orbit and each fiber. -/
namespace Manin
open MeasureTheory Set

variable {J G A : Type*} [MeasurableSpace G] [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {ξ : G → A} {s : J → A → ℝ} {u : G → J → ℝ}

theorem big_exceptional_coordinates (hξ : Measurable ξ) (hs : ∀ j, Continuous (s j))
    (hn : ∀ g j, Real.exp (-u g j) = s j (ξ g)) :
    Measurable u ∧ ∀ j, ∃ r : ℝ, ∀ g, r ≤ u g j := by
  constructor
  · refine measurable_pi_iff.mpr fun j => ?_
    have h : (fun g => u g j) = fun g => -Real.log (s j (ξ g)) := by
      funext g
      rw [← hn,Real.log_exp,neg_neg]
    rw [h]
    exact ((hs j).measurable.comp hξ).log.neg
  · intro j
    obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn (hs j).continuousOn
    refine ⟨-R,fun g => ?_⟩
    have hb := hR (ξ g) (mem_univ _)
    rw [← hn,Real.norm_of_nonneg (Real.exp_pos _).le] at hb
    linarith [Real.add_one_le_exp (-u g j)]

variable [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

theorem big_exceptional_projection {dg : Measure G} (hℓ : ∀ j, 0 < ℓ j)
    (h : BigExceptionalLaw ℓ κ dg u) (hu : Measurable u)
    (hl : ∀ j, ∃ r : ℝ, ∀ g, r ≤ u g j) :
    let p := fun g => bigHeightProjection ℓ κ (u g)
    Measurable p ∧ (∃ r, ∀ g, r ≤ p g) ∧
      IsFiniteMeasure ((bigBaseWeight ℓ κ dg u).map p) ∧
      0 < ((bigBaseWeight ℓ κ dg u).map p).real univ := by
  intro p
  have hp : Measurable p := (bigHeightProjection ℓ κ).continuous.measurable.comp hu
  letI := h.finite
  refine ⟨hp,big_projection_lower κ hℓ hl,Measure.isFiniteMeasure_map _ p,?_⟩
  rw [map_measureReal_apply hp MeasurableSet.univ,preimage_univ,measureReal_def,
    bigBaseWeight,bumpMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hn : ∀ᵐ g ∂dg, 0 ≤ (Real.exp (∑ j, ℓ j * u g j)) ^ (-bigA ℓ κ) :=
    Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (Real.exp_pos _).le _
  rw [← integral_eq_lintegral_of_nonneg_ae
    (f := fun g => (Real.exp (∑ j, ℓ j * u g j)) ^ (-bigA ℓ κ)) hn
    h.integrable.aestronglyMeasurable]
  exact h.positive

end Manin
