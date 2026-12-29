import HilbertHarmonicProjectivePlace
import HilbertMixedHaarExistence
import HilbertMixedUnitTransport
import HilbertMixedUnitSigma
import HilbertUnitTransform

/-! §23, lines 5207–5215. Multiplicative Haar measure on the punctured
field, normalized on the unit shell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "U" => unitShell w
local notation "λ₀" => localHaar w.maximalIdeal

theorem harmonic_additive_unit (a : K) (ha : ‖a‖ = 1) :
    MeasurePreserving (fun x => a*x) λ₀ λ₀ := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  let T : K ≃ₜ+ K := {
    toFun := (a * ·)
    invFun := (a⁻¹ * ·)
    left_inv := inv_mul_cancel_left₀ hn
    right_inv := mul_inv_cancel_left₀ hn
    map_add' := mul_add a
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }
  let B : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Metric.closedBall 0 1,isCompact_closedBall _ _⟩,
      ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩⟩
  have he : T ⁻¹' (B : Set K) = B := by
    ext x
    change a*x ∈ Metric.closedBall (0:K) 1 ↔ x ∈ Metric.closedBall (0:K) 1
    simp [Metric.mem_closedBall,norm_mul,ha]
  refine ⟨T.continuous.measurable,?_⟩
  change (λ₀).map T = λ₀
  have h := Measure.addHaarMeasure_unique ((λ₀).map T) B
  rw [Measure.map_apply (show Measurable T from T.continuous.measurable) B.isCompact.measurableSet,he] at h
  exact h.trans (Measure.addHaarMeasure_unique λ₀ B).symm

theorem harmonic_additive_shell :
    (λ₀) U = ENNReal.ofReal (1-q⁻¹) := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have h : (λ₀).real U = 1-q⁻¹ := by
    rw [shell_diff,measureReal_diff (Metric.closedBall_subset_closedBall
      (inv_lt_one_of_one_lt₀ hq).le) measurableSet_closedBall
      (isCompact_closedBall _ _).measure_ne_top,unit_radius,small_radius]
  rw [← h,Measure.real,ENNReal.ofReal_toReal]
  rw [shell_diff]
  exact ne_of_lt ((measure_mono Set.diff_subset).trans_lt (isCompact_closedBall _ _).measure_lt_top)

def harmonicPushedHaar : Measure K :=
  (mixed_local_haar_exists w).choose.map Units.val

theorem harmonic_pushed_sigma : SigmaFinite (harmonicPushedHaar w) := by
  let ρ := (mixed_local_haar_exists w).choose
  letI : ρ.IsHaarMeasure := (mixed_local_haar_exists w).choose_spec.1
  letI := mixed_finite_unit_sigma w ρ
  exact mixed_unit_map_sigma ρ

theorem harmonic_pushed_zero : harmonicPushedHaar w {0} = 0 := by
  rw [harmonicPushedHaar,Measure.map_apply (mixed_unit_embedding K).measurable
    (measurableSet_singleton _)]
  simp [Set.preimage]

theorem harmonic_pushed_shell : harmonicPushedHaar w U = 1 := by
  rw [harmonicPushedHaar,Measure.map_apply (mixed_unit_embedding K).measurable
    (tt_unit_open w).measurableSet]
  exact (mixed_local_haar_exists w).choose_spec.2

theorem harmonic_pushed_scale (a : K) (ha : a ≠ 0) :
    MeasurePreserving (fun x => a*x) (harmonicPushedHaar w) (harmonicPushedHaar w) := by
  let ρ := (mixed_local_haar_exists w).choose
  letI : ρ.IsHaarMeasure := (mixed_local_haar_exists w).choose_spec.1
  have hm := (mixed_unit_embedding K).measurable
  have hf : Measurable (fun x : K => a*x) := measurable_const.mul measurable_id
  refine ⟨hf,?_⟩
  change (ρ.map Units.val).map _ = ρ.map Units.val
  rw [Measure.map_map hf hm]
  have h := measurePreserving_mul_left ρ (Units.mk0 a ha)
  exact (Measure.map_map hm h.measurable).symm.trans (congrArg (Measure.map Units.val) h.map_eq)

theorem harmonic_shell_translation (ν : Measure K)
    (inv : ∀ a : K, ‖a‖ = 1 → MeasurePreserving (fun y => a*y) ν ν)
    (a : K) (ha : ‖a‖ = 1) :
    MeasurePreserving (fun y => a*y) (ν.restrict U) (ν.restrict U) := by
  have h := (inv a ha).restrict_preimage (tt_unit_open w).measurableSet
  have e : (fun y => a*y) ⁻¹' U = U := by
    ext y
    change ‖a*y‖ = 1 ↔ ‖y‖ = 1
    rw [norm_mul,ha,one_mul]
  rwa [e] at h

/-- Uniqueness on the compact multiplicative unit group, written on the
field to avoid changing the measurable space of the Kirillov model. -/
theorem harmonic_shell_unique (ν η : Measure K) [SFinite ν] [SFinite η]
    (iv : ∀ a : K, ‖a‖ = 1 → MeasurePreserving (fun y => a*y) ν ν)
    (ie : ∀ a : K, ‖a‖ = 1 → MeasurePreserving (fun y => a*y) η η)
    (hv : ν U = 1) (he : η U = 1) :
    ν.restrict U = η.restrict U := by
  ext s hs
  let f : K → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have h (α β : Measure K) (hα : α U = 1)
      (hβ : ∀ a : K, ‖a‖ = 1 → MeasurePreserving (fun y => a*y) β β) :
      (∫⁻ x in U, ∫⁻ y in U, f (x*y) ∂β ∂α) = β.restrict U s := by
    calc
      _ = ∫⁻ _x in U, ∫⁻ y in U, f y ∂β ∂α := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (tt_unit_open w).measurableSet] with x hx
        exact (harmonic_shell_translation w β hβ x hx).lintegral_comp hf
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply_univ,hα,mul_one]
        exact lintegral_indicator_one hs
  rw [← h ν η hv ie,← h η ν he iv]
  have hm : Measurable (Function.uncurry fun x y : K => f (x*y)) :=
    hf.comp (measurable_fst.mul measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [mul_comm]

theorem harmonic_pushed_density :
    (harmonicPushedHaar w).restrict U =
      ENNReal.ofReal (1-q⁻¹)⁻¹ • (λ₀).restrict U := by
  letI := harmonic_pushed_sigma w
  rw [← Measure.restrict_smul]
  refine harmonic_shell_unique w _ _ (fun a ha => harmonic_pushed_scale w a
    (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)))
    (fun a ha => (harmonic_additive_unit w a ha).smul_measure _)
    (harmonic_pushed_shell w) ?_
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hp := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  rw [Measure.smul_apply,smul_eq_mul,harmonic_additive_shell,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

end QuadraticTwists.Hilbert.Hecke

