import HilbertMixedExceptionalSplit
import HilbertMixedBadIntegral
import HilbertMixedUnitTransport

/-! §25, v1 lines 5673–5766. The normalized torus measures agree off
zero. This identifies the exceptional measures for each projected orbit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  adelicMeas adelicBorel
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 200000

section Local
variable (w : FinitePlace F)
local notation "X" => fieldAt w
variable (ν : Measure (fieldAt w)ˣ) [ν.IsHaarMeasure]

theorem mixed_field_identification (hν : ν (Units.val ⁻¹' unitShell w) = 1)
    (m : Measure X) (inv : ∀ a : X, a ≠ 0 → MeasurePreserving (fun z => a*z) m m)
    (hm : m (unitShell w) = 1) :
    (ν.map Units.val).restrict {0}ᶜ = m.restrict {0}ᶜ := by
  let e := mixed_unit_embedding X
  let b := m.comap (Units.val : Xˣ → X)
  let U : Set Xˣ := Units.val ⁻¹' unitShell w
  have ho : IsOpen U := by
    apply IsOpen.preimage Units.continuous_val
    rw [shell_diff]
    exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).sdiff Metric.isClosed_closedBall
  have hu : b U = 1 := by
    unfold b
    rw [e.comap_apply]
    unfold U
    rw [Set.image_preimage_eq_of_subset,hm]
    intro x hx
    refine ⟨Units.mk0 x ?_, rfl⟩
    intro h
    change ‖x‖ = 1 at hx
    simp [h] at hx
  letI : b.IsMulLeftInvariant := by
    constructor
    intro u
    ext1 s hs
    rw [Measure.map_apply (measurable_const_mul u) hs]
    unfold b
    rw [e.comap_apply,e.comap_apply]
    have he : Units.val '' ((u * ·) ⁻¹' s) =
        (u.val * ·) ⁻¹' (Units.val '' s) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨u*z,hz,rfl⟩
      rintro ⟨y,hy,hyx⟩
      refine ⟨u⁻¹*y, ?_, ?_⟩
      · change u * (u⁻¹ * y) ∈ s
        simpa using hy
      rw [Units.val_mul,hyx,← mul_assoc,Units.inv_mul,one_mul]
    rw [he, ← Measure.map_apply (measurable_const_mul u.val) (e.measurableSet_image' hs),
      (inv u.val u.ne_zero).map_eq]
  letI : LocallyCompactSpace Xˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := X)).locallyCompactSpace
  letI : IsFiniteMeasureOnCompacts b :=
    ⟨fun _ hk => measure_lt_top_of_isCompact_of_isMulLeftInvariant U ho
      ⟨1,show ‖(1:X)‖ = 1 from norm_one⟩ (hu.trans_lt ENNReal.one_lt_top).ne hk⟩
  have hb := Measure.isMulLeftInvariant_eq_smul b ν
  have heq : b = ν := by
    have hn : ν U = 1 := hν
    rw [hb,Measure.smul_apply,hn] at hu
    have hc : Measure.haarScalarFactor b ν = 1 := by
      apply ENNReal.coe_injective
      change (Measure.haarScalarFactor b ν : ℝ≥0∞) * 1 = 1 at hu
      simpa using hu
    rw [hb,hc,one_smul]
  have hr : Set.range (Units.val : Xˣ → X) = {0}ᶜ :=
    Set.ext fun x => ⟨by rintro ⟨u,rfl⟩; exact u.ne_zero,fun h => ⟨Units.mk0 x h,rfl⟩⟩
  rw [← (mixed_unit_transport ν).map_eq,← heq]
  unfold b
  rw [e.map_comap,hr]

end Local

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (hν : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
include hν

theorem mixed_stage_exceptional (w : P) (hw : w ∈ E) :
    mixedSplitExceptional dF (fun v => (ν v).map Units.val) w =
      mixedPunctured w (L w hw) := by
  let N := L w hw
  unfold mixedSplitExceptional mixedPunctured mixedMeasure
  rw [mixed_field_identification w (ν w) (hν w) N.P.ν N.H.inv (mixed_excluded_mass w N),
    Measure.restrict_prod_eq_prod_univ]
  rfl

end QuadraticTwists.Hilbert.Hecke
