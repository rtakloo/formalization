import HilbertTraceCovolume
import HilbertRegularDifferent
import HilbertDomainSquare
import HilbertMixedBoxCalibration
import HilbertMixedVolume

/-! §§24–25. One additive probability domain for WW. Its mass fixes
the normalization on every cylinder, including arbitrary translated
inverse ideal boxes with independent real windows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "cF" => differentScale dF
local notation "ι" => algebraMap F A
local notation "ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  planeAction localMeas localBorel localProper hHaar pairSigma pairInv
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem ww_box_from_mass (μ : Measure A) [μ.IsAddHaarMeasure] {s : Set A}
    (hs : IsAddFundamentalDomain F s μ) (hv : μ s = 1) :
    μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ := by
  have hn : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
  have hp := Real.sqrt_pos.2 (abs_pos.mpr hn)
  rw [trace_domain_mass μ hs] at hv
  rw [different_norm_discriminant F,Nat.cast_natAbs,Int.cast_abs,ENNReal.ofReal_inv_of_pos hp,
    ← one_mul (ENNReal.ofReal _ )⁻¹,← hv,mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,mul_one]

omit [Countable F] in
theorem ww_line_window (μ : Measure A) [μ.IsAddHaarMeasure]
    (T : Finset P) (B : ∀ w : P, Set (fieldAt w)) (hB : ∀ w, MeasurableSet (B w))
    (R : V → Set ℝ) (hR : ∀ j, MeasurableSet (R j)) :
    μ (lineProj T ⁻¹' (Set.univ.pi (fun w : T => B w.val) ×ˢ Set.univ.pi R) ∩ cylinder T) =
      μ (stdBox F) * ((∏ w ∈ T, localHaar w.maximalIdeal (B w)) * ∏ j, volume (R j)) := by
  have hm := (MeasurableSet.univ_pi (fun w : T => hB w.val)).prod (MeasurableSet.univ_pi hR)
  have h := (line_projection T μ).measure_preimage hm.nullMeasurableSet
  rw [Measure.restrict_apply (line_meas T hm),Measure.smul_apply,smul_eq_mul,lineHaar,
    Measure.prod_prod,Measure.pi_pi,volume_pi,Measure.pi_pi] at h
  rw [h,← prod_coe_sort T (fun w => localHaar w.maximalIdeal (B w))]

omit [Countable F] in
theorem ww_inverse_ideal_window (μ : Measure A) [μ.IsAddHaarMeasure]
    (I : Ideal (𝓞 F)) (hI : I ≠ 0) :
    ∃ T : Finset P, (∀ w ∉ T, localExponent I w = 0) ∧
      ∀ (z : ∀ w : P, fieldAt w) (R : V → Set ℝ), (∀ j, MeasurableSet (R j)) →
        μ (lineProj T ⁻¹' (Set.univ.pi (fun w : T => Metric.closedBall (z w.val)
          ((Ideal.absNorm w.val.maximalIdeal.asIdeal:ℝ) ^ localExponent I w.val)) ×ˢ
          Set.univ.pi R) ∩ cylinder T) =
          μ (stdBox F) * ((Ideal.absNorm I:ℝ≥0∞) * ∏ j, volume (R j)) := by
  obtain ⟨T,hT,he⟩ := ideal_places hI
  refine ⟨T,hT,?_⟩
  intro z R hR
  let B := fun w : P => Metric.closedBall (z w)
    ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ localExponent I w)
  rw [ww_line_window μ T B (fun w => Metric.isClosed_closedBall.measurableSet) R hR]
  have e := congrArg Ideal.absNorm he
  simp only [map_prod,map_pow] at e
  unfold B
  simp only [mixed_translated_volume,ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,← e,Nat.cast_prod,Nat.cast_pow]

theorem ww_trace_windows (μ : Measure A) [μ.IsAddHaarMeasure] [SigmaFinite μ] {s : Set A}
    (hs : IsAddFundamentalDomain F s μ) (hv : μ s = 1)
    (T : Finset P) (hT : ∀ w ∉ T, dF w = 0) :
    μ (stdBox F) = (∏ w ∈ T, cF w) ∧
    MeasurePreserving (adeleProj T)
      ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (weightedHaar cF T) ∧
    ∀ (B : ∀ w : P, Set (fieldAt w)), (∀ w, MeasurableSet (B w)) →
      ∀ (R : V → Set ℝ), (∀ j, MeasurableSet (R j)) →
      μ (lineProj T ⁻¹' (Set.univ.pi (fun w : T => B w.val) ×ˢ Set.univ.pi R) ∩ cylinder T) =
        (∏ w ∈ T, (cF w • localHaar w.maximalIdeal : Measure (fieldAt w)) (B w)) *
          ∏ j, volume (R j) := by
  have hm := (ww_box_from_mass μ hs hv).trans (mixed_different_mass T hT).symm
  have hu (w : P) (hw : w ∉ T) : cF w = 1 := by simp [differentScale,hT w hw]
  refine ⟨hm,weighted_factor μ cF T T (Subset.refl _) hu
    (fun w => ((different_range dF w).2.trans_lt ENNReal.one_lt_top).ne)
    (fun w => (different_range dF w).1) hm,?_⟩
  intro B hB R hR
  rw [ww_line_window μ T B hB R hR,hm]
  simp only [Measure.smul_apply,smul_eq_mul,prod_mul_distrib,mul_assoc]

variable (F)
theorem ww_calibrated_trace :
    ∃ (μ : Measure A) (s : Set A), μ.IsAddHaarMeasure ∧ μ.Regular ∧ SigmaFinite μ ∧
      IsAddFundamentalDomain F s μ ∧ IsAddFundamentalDomain (F × F) (s ×ˢ s) (μ.prod μ) ∧
      μ s = 1 ∧ IsFiniteMeasure (μ.restrict s) ∧ (μ.restrict s).real Set.univ = 1 ∧
      (∀ h : A, ∃ τ : A → A, MeasurePreserving τ (μ.restrict s) (μ.restrict s) ∧
        ∀ᵐ x ∂μ.restrict s, ∃ b : F, τ x = x + h + ι b) ∧
      (∀ a b : F, (∫ x in s, ψ (ι a*x) * star (ψ (ι b*x)) ∂μ) = if a = b then 1 else 0) ∧
      MeasurePreserving (reflectPlane (F:=F)) (μ.prod μ) (μ.prod μ) ∧
      (∀ T : Finset P, MeasurePreserving (lineProj T) (μ.restrict (cylinder T))
        (μ (stdBox F) • lineHaar T)) ∧
      (∀ T : Finset P, (∀ w ∉ T, dF w = 0) →
        μ (stdBox F) = (∏ w ∈ T, cF w) ∧ MeasurePreserving (adeleProj T)
          ((μ.prod μ).restrict ((cylinder T).prod (cylinder T))) (weightedHaar cF T)) := by
  obtain ⟨_,_,_,μ,hμ,hr,hσ,hm,hp,_⟩ := regular_different F
  have hs := trace_domain_fundamental μ
  have hv := trace_domain_mass_one μ hm hs
  let s := traceProjection ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F) ∩
    (cylinder (F:=F) ∅ : Set A)
  have h1 : (μ.restrict s) Set.univ = 1 := (Measure.restrict_apply_univ s).trans hv
  haveI : IsFiniteMeasure (μ.restrict s) := ⟨by rw [h1]; exact ENNReal.one_lt_top⟩
  have h2 : (μ.restrict s).real Set.univ = 1 := by rw [Measure.real,h1,ENNReal.toReal_one]
  refine ⟨μ,s,hμ,hr,hσ,hs,domain_square hs,hv,inferInstance,h2,domain_translations hs,
    ?_,hp,fun T => line_projection T μ,?_⟩
  · intro a b
    have e := (trace_orthogonality (s:=s) hs a b).2
    rw [h2,Complex.ofReal_one] at e
    exact e
  intro T hT
  have hw := ww_trace_windows μ hs hv T hT
  exact ⟨hw.1,hw.2.1⟩

end QuadraticTwists.Hilbert.Hecke
