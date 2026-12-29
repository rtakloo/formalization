import HilbertMixedNormFactors
import HilbertMixedAdeleIntegral
import HilbertMixedAbsoluteSum
import HilbertMixedUnitTransport

/-! §25, lines 5700–5735. Compute the integral of the norm for each
regular orbit using a common enlargement for that orbit only. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
variable [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure] [Countable F]
variable (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
attribute [local instance] adelicMeas adelicBorel
variable (η : Measure (AdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure]
open Oscillation
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
variable (n : InfinitePlace F → ℕ)

theorem mixed_raw_norm_mass (k : ℕ) (x : ℝ) :
    (∫ p, ‖mixedRealRaw k (some x) p‖
      ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume) =
      mixedJointMass k x := by
  let f := fun z : ℝ => ENNReal.ofReal (|z|⁻¹)
  have hf : Measurable f := by unfold f; fun_prop
  have hp : Measurable (fun p : ℝ × ℝ => f p.1) := hf.comp measurable_fst
  have ht : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, f p.1 < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [prod_withDensity_left hf,integral_withDensity_eq_integral_toReal_smul hp ht,mixedJointMass]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp only
  rw [show (f p.1).toReal = |p.1|⁻¹ from ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,mixedRealJoint,mixedRealRaw,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_abs,div_eq_mul_inv,mul_comm]

omit [IsTotallyReal F] [Countable F] in
theorem mixed_field_dilation (w : P) (a : fieldAt w) (ha : a ≠ 0) :
    MeasurePreserving (fun z => a*z) ((ν w).map Units.val) ((ν w).map Units.val) := by
  have hval := (mixed_unit_embedding (fieldAt w)).measurable
  have hp := measurePreserving_mul_left (ν w) (Units.mk0 a ha)
  have hm' : Measurable (fun z => a*z) := (continuous_const.mul continuous_id).measurable
  refine ⟨hm',?_⟩
  rw [Measure.map_map hm' hval]
  exact (Measure.map_map hval hp.measurable).symm.trans (congrArg (Measure.map Units.val) hp.map_eq)

variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hη : η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
  (hE : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
  (matchE : ∀ w (hw : w ∈ E), ((ν w).map Units.val).restrict {0}ᶜ =
    (L w hw).P.ν.restrict {0}ᶜ)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
  (hb : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (hn : ∀ j, 3 ≤ n j) (he : ∀ j, Even (n j+1))

include h hρ hη hE matchE hc hb hn he
omit [η.IsAddHaarMeasure] [Countable F] in
theorem mixed_stage_norm (t : Fˣ) (T : Finset P) (hs : E ⊆ T) (ht : mixedActive E r t ⊆ T) :
    let m := ((Measure.pi fun w : T => ν w.val).prod (Measure.pi fun _ : V => ρ)).prod
      (η (stdBox F) • lineHaar T)
    Integrable (mixedStageTest T E τ L r n (some (t:F))) m ∧
    (∫ p, ‖mixedStageTest T E τ L r n (some (t:F)) p‖ ∂m) =
       mixedFiniteMass E (fun w => (ν w).map Units.val) τ L r t * mixedArchMass n t := by
  haveI : ∀ w, SigmaFinite (ν w) := fun w => mixed_finite_unit_sigma w (ν w)
  let v := fun w : P => (ν w).map Units.val
  haveI : ∀ w, SigmaFinite (v w) := fun w => mixed_unit_map_sigma (ν w)
  have inv (w : P) (_ : w ∉ E) := mixed_field_dilation ν w
  have mass (w : P) (_ : w ∉ E) : v w (unitShell w) = 1 := by
    unfold v
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable (shell_meas w)]
    exact h w
  let g := fun j => mixedRealRaw (n j) (some (arch IsTotallyReal.isReal (t:F) j))
  obtain ⟨hi,_,hnorm⟩ := mixed_stage_factors T E hs hE η hη ν ρ hρ (mixedNormTest E τ L r t) g
    (fun w hw => (mixed_bad_norm_local E τ L v r matchE hb t w hw).1)
    (fun w hw => (mixed_good_norm_local E τ L v r inv mass hc t w (mem_sdiff.mp hw).2).1)
    (fun j => (mixed_real_density _ (hn j) (he j) _).1)
  have ht' : mixedActive E r t ⊆ T \ E :=
    fun w hw => mem_sdiff.mpr ⟨ht hw,(mem_sdiff.mp hw).2⟩
  have hf := mixed_finite_norm_factors E τ L v r matchE hb inv mass hc t (T \ E) ht' sdiff_disjoint
  refine ⟨hi,hnorm.trans (congrArg₂ (· * ·) hf ?_)⟩
  exact prod_congr rfl fun j _ => mixed_raw_norm_mass _ _

include hm in
theorem mixed_adele_norm (t : Fˣ) :
    Integrable (mixedAdeleTest E τ L r n (some (t:F))) (μ.prod η) ∧
    (∫ p, ‖mixedAdeleTest E τ L r n (some (t:F)) p‖ ∂μ.prod η) =
       mixedFiniteMass E (fun w => (ν w).map Units.val) τ L r t * mixedArchMass n t := by
  obtain ⟨U,hU,hu⟩ := mixed_stage_pullback E τ L r n (some (t:F)) hc
  let T := U ∪ mixedActive E r t
  letI := adelic_sigma F
  letI := mixed_idele_sigma_finite μ
  have hp := mixed_pair_projection T ν ρ μ h hm η
  have hw : MeasurableSet ((mixedCylinder T : Set Aˣ) ×ˢ (cylinder T : Set A)) :=
    (mixed_cylinder_open T).measurableSet.prod (cylinder_open T).measurableSet
  obtain ⟨hi,hi'⟩ := mixed_stage_norm ν ρ h η E τ L r n hρ hη hE matchE hc hb hn he t T
    (hU.trans subset_union_left) subset_union_right
  rw [hu T subset_union_left]
  refine ⟨(integrable_indicator_iff hw).mpr ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi),?_⟩
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator hw]
  refine Eq.trans ?_ hi'
  have hf := hi.norm.aestronglyMeasurable
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf).symm

include hm in
theorem mixed_adele_absolute_sum (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) :
    Summable (fun t : Fˣ => ∫ p, ‖mixedAdeleTest E τ L
      (heckeExponents (S:=S) (K:=K) I) n (some (t:F)) p‖ ∂μ.prod η) := by
  let v := fun w : P => (ν w).map Units.val
  have mass (w : P) (_ : w ∉ E) : v w (unitShell w) = 1 := by
    unfold v
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable (shell_meas w)]
    exact h w
  refine (mixed_absolute_sum E v τ mass hc L bad (fun w _ => mixed_field_dilation ν w)
    hb I hl hu cop n hn).congr fun t => ?_
  exact (mixed_adele_norm ν ρ μ h hm η E τ L (heckeExponents (S:=S) (K:=K) I)
    n hρ hη hE matchE hc hb hn he t).2.symm

end QuadraticTwists.Hilbert.Hecke
