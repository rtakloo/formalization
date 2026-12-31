import Manin.RelativeRectangle
import Manin.RelativeIndicator
import Manin.StageBase

/-! Conclusion in (S). Restrict the scalar test to one rectangle in
the Brauer–Manin set. The total mass in the coefficient is the mass
of that rectangle for the full adelic measure. -/
namespace Manin

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

variable {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    (S : Finset ι) (C : ∀ v, Set (Y v)) {β b : ℝ≥0}
    {ω : Measure (∀ v, Y v)} {B : Set (∀ v, Y v)}
    (hω : ω = b • Measure.infinitePi m) (hB : Set.pi univ C ⊆ B)
    (hC : ∀ v, MeasurableSet (C v)) (hS : ∀ v ∉ S, C v = univ)
    (hpos : ∀ v, 0 < m v (C v))

include hω hB hC hS hpos

theorem relative_rectangle_scale :
    letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
      fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
    (β • ω.restrict B).restrict (Set.pi univ C) =
      (β * (ω (Set.pi univ C)).toNNReal) •
        Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v)) := by
  letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
    fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hB, mul_smul]
  congr 1
  have hf : ω (Set.pi univ C) ≠ ⊤ := by
    rw [hω]
    exact measure_ne_top _ _
  change ω.restrict (Set.pi univ C) = ((ω (Set.pi univ C)).toNNReal : ℝ≥0∞) •
    Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v))
  rw [ENNReal.coe_toNNReal hf,hω,Measure.restrict_smul,
    relative_rectangle_restrict m S C hC hS hpos,Measure.smul_apply,
    relative_rectangle_mass m S C hC hS]
  change (b : ℝ≥0∞) • ((∏ v ∈ S, m v (C v)) •
    Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v))) =
    ((b : ℝ≥0∞) * (∏ v ∈ S, m v (C v))) •
      Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v))
  rw [smul_smul]

variable {D W : Type*} [MeasurableSpace D] [NormedAddCommGroup W]
    [MeasurableSpace W] [∀ v, TopologicalSpace (Y v)]
    [OpensMeasurableSpace (∀ v, Y v)] {ν : Measure D} {dw : Measure W}
    {y : D → ∀ v, Y v} {u : D → W} {ψ : W → ℝ} {l : Filter W}

theorem relative_scalar
    (hcl : IsClopen (Set.pi univ C)) (hy : Measurable y) (hn : ∀ w, 0 ≤ ψ w)
    (hv : ∀ φ : (∀ v, Y v) → ℂ, Continuous φ →
      Tendsto (fun t => ∫ g, φ (y g) ∂nilWindow ν u ψ t) l
        (𝓝 ((∫ z, φ z ∂(β • ω.restrict B)) * ((∫ w, ψ w ∂dw : ℝ) : ℂ)))) :
    letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
      fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
    0 ≤ (β : ℝ) * ω.real (Set.pi univ C) * (∫ w, ψ w ∂dw) ∧
    ScalarStageTests (fun v => ProbabilityTheory.cond (m v) (C v)) y
      (nilWindow (ν.restrict (y ⁻¹' Set.pi univ C)) u ψ) l
      ((β : ℝ) * ω.real (Set.pi univ C) * (∫ w, ψ w ∂dw)) := by
  letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
    fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
  refine ⟨mul_nonneg (mul_nonneg β.coe_nonneg measureReal_nonneg) (integral_nonneg hn),?_⟩
  intro φ _ hφ _
  have h := hv _ (hcl.continuous_indicator hφ)
  have hm := hcl.isClosed.measurableSet
  rw [integral_indicator hm,relative_rectangle_scale m S C hω hB hC hS hpos,
    integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul,
    mul_assoc,mul_comm (∫ z, φ z ∂Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v))),
    ← mul_assoc,← Complex.ofReal_mul] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [relative_indicator_window (hy hm),← integral_indicator (hy hm)]
  exact integral_congr_ae (Eventually.of_forall fun g => by
    dsimp only
    by_cases hmem : y g ∈ Set.pi univ C
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]
    · rw [Set.indicator_of_not_mem hmem,Set.indicator_of_not_mem (show g ∉ y ⁻¹' Set.pi univ C from hmem)])

end Manin
