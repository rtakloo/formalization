import HilbertTTDualWindow
import HilbertTTBadMellin
import HilbertLineHaar

/-! §24, lines 5405–5414. The additive normalization for the
Poisson step of §26. Compute the dilation of a standard adelic box
by finite projection, retaining every nonunit place of a fixed idèle.
The Haar comparison follows the argument of tt_local_dilation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar
  ttAfMeas ttAfBorel

omit [IsTotallyReal F] in
theorem tt_dilation_finite (w : P) (a b : fieldAt w) (h : a*b = 1) :
    localHaar w.maximalIdeal ((b * ·) ⁻¹'
      (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w))) = ENNReal.ofReal ‖a‖ := by
  let μ := localHaar w.maximalIdeal
  have hb := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have e : μ.map (b * ·) = ENNReal.ofReal ‖a‖ • μ := by
    conv_rhs => unfold μ; rw [← tt_local_dilation w b hb]
    rw [smul_smul,← ENNReal.ofReal_mul (norm_nonneg a),← norm_mul,h,norm_one,
      ENNReal.ofReal_one,one_smul]
  have hm : MeasurableSet (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w)) := by
    rw [integral_ball]
    exact Metric.isClosed_closedBall.measurableSet
  rw [← Measure.map_apply (measurable_const_mul b) hm,e,Measure.smul_apply,smul_eq_mul,
    unit_mass,mul_one]

theorem tt_dilation_real (a b : ℝ) (h : a*b = 1) :
    volume ((b * ·) ⁻¹' Set.Ioo (0:ℝ) 1) = ENNReal.ofReal ‖a‖ := by
  have hb := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have e : volume.map (b * ·) = ENNReal.ofReal ‖a‖ • (volume : Measure ℝ) := by
    conv_rhs => rw [← Real.smul_map_volume_mul_left hb]
    rw [smul_smul,Real.norm_eq_abs,← ENNReal.ofReal_mul (abs_nonneg a),← abs_mul,h,
      abs_one,ENNReal.ofReal_one,one_smul]
  rw [← Measure.map_apply (measurable_const_mul b) measurableSet_Ioo,e,
    Measure.smul_apply,smul_eq_mul,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]

variable (T : Finset (FinitePlace F)) (z : (AdeleRing (𝓞 F) F)ˣ)

def ttDilationBox : Set ((∀ w : T, fieldAt w.val) × (V → ℝ)) :=
  (Set.univ.pi fun w : T => (finiteAxisCoord w.val (z⁻¹).val * ·) ⁻¹'
    (w.val.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w.val))) ×ˢ
  (Set.univ.pi fun v : V => (realAxisCoord v (z⁻¹).val * ·) ⁻¹' Set.Ioo (0:ℝ) 1)

theorem tt_dilation_open : IsOpen (ttDilationBox T z) := by
  apply IsOpen.prod
  · apply isOpen_set_pi Set.finite_univ
    intro w _
    rw [integral_ball]
    exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage
      (continuous_const.mul continuous_id)
  exact isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_Ioo.preimage (continuous_const.mul continuous_id)

variable (hs : Function.mulSupport (fun w : FinitePlace F => ‖finiteAxisCoord w z.val‖) ⊆ T)

include hs in
theorem tt_dilation_volume :
    lineHaar T (ttDilationBox T z) = ENNReal.ofReal (mellinNorm z) := by
  have hf (w : T) := tt_dilation_finite w.val (finiteAxisCoord w.val z.val)
    (finiteAxisCoord w.val (z⁻¹).val) (by rw [← map_mul,Units.mul_inv,map_one])
  have hr (v : V) := tt_dilation_real (realAxisCoord v z.val) (realAxisCoord v (z⁻¹).val)
    (by rw [← map_mul,Units.mul_inv,map_one])
  unfold lineHaar ttDilationBox
  rw [Measure.prod_prod,Measure.pi_pi,volume_pi,Measure.pi_pi]
  simp_rw [hf,hr]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => norm_nonneg _),
    mul_comm,mellinNorm,finprod_eq_prod_of_mulSupport_subset _ hs]
  rw [← prod_attach T]
  rfl


include hs in
omit [IsTotallyReal F] in
theorem tt_dilation_cylinder (x : A) :
    (z⁻¹).val * x ∈ cylinder T ↔ x ∈ cylinder T := by
  have eq (w : P) (hw : w ∉ T) :
      ‖finiteAxisCoord w ((z⁻¹).val * x)‖ = ‖finiteAxisCoord w x‖ := by
    have hn : ‖finiteAxisCoord w z.val‖ = 1 := by
      by_contra h
      exact hw (hs h)
    have he : ‖finiteAxisCoord w z.val‖ * ‖finiteAxisCoord w (z⁻¹).val‖ = 1 := by
      rw [← norm_mul,← map_mul,Units.mul_inv,map_one,norm_one]
    rw [hn,one_mul] at he
    rw [map_mul,norm_mul,he,one_mul]
  have iff (v : HeightOneSpectrum (𝓞 F)) (hv : FinitePlace.mk v ∉ T) :
      ((z⁻¹).val * x).2 v ∈ v.adicCompletionIntegers F ↔ x.2 v ∈ v.adicCompletionIntegers F := by
    let cond := fun u : HeightOneSpectrum (𝓞 F) =>
      ((z⁻¹).val * x).2 u ∈ u.adicCompletionIntegers F ↔ x.2 u ∈ u.adicCompletionIntegers F
    have hh : cond (FinitePlace.mk v).maximalIdeal := by
      let w := FinitePlace.mk v
      change Valued.v (finiteAxisCoord w ((z⁻¹).val * x)) ≤ 1 ↔ Valued.v (finiteAxisCoord w x) ≤ 1
      rw [← completion_le w.maximalIdeal,← completion_le w.maximalIdeal,eq w hv]
    rw [FinitePlace.maximalIdeal_mk] at hh
    exact hh
  exact ⟨fun h v hv => (iff v hv).mp (h v hv),fun h v hv => (iff v hv).mpr (h v hv)⟩

include hs in
theorem tt_dilation_preimage :
    ((z⁻¹).val * ·) ⁻¹' stdBox F =
      lineProj T ⁻¹' ttDilationBox T z ∩ (cylinder T : Set A) := by
  rw [← line_preimage T]
  ext x
  simp only [Set.mem_preimage,Set.mem_inter_iff,SetLike.mem_coe,tt_dilation_cylinder T z hs]
  refine and_congr_left fun _ => ?_
  change ((∀ w : T, w ∈ Set.univ → finiteAxisCoord w.val ((z⁻¹).val * x) ∈
      w.val.maximalIdeal.adicCompletionIntegers F) ∧
    (∀ v : V, v ∈ Set.univ → realAxisCoord v ((z⁻¹).val * x) ∈ Set.Ioo (0:ℝ) 1)) ↔ _
  simp only [map_mul]
  rfl


theorem tt_dilation_box_mass (μ : Measure A) [μ.IsAddHaarMeasure] :
    μ (((z⁻¹).val * ·) ⁻¹' stdBox F) = ENNReal.ofReal (mellinNorm z) * μ (stdBox F) := by
  let U := (mellinNorm_support z).toFinset
  have hu : Function.mulSupport (fun w : P => ‖finiteAxisCoord w z.val‖) ⊆ U := by
    intro w hw
    exact (mellinNorm_support z).mem_toFinset.mpr hw
  have ho := (tt_dilation_open U z).measurableSet
  have he := (line_projection U μ).map_eq
  have h := congrArg (fun ν : Measure ((∀ w : U, fieldAt w.val) × (V → ℝ)) =>
    ν (ttDilationBox U z)) he
  dsimp only at h
  rw [Measure.map_apply (line_meas U) ho,Measure.restrict_apply (line_meas U ho),
    Measure.smul_apply,smul_eq_mul,tt_dilation_volume U z hu,mul_comm] at h
  rw [tt_dilation_preimage U z hu,h]

variable [Countable F]
attribute [local instance] addA

/-- The pushforward, with the inverse in the argument, has Jacobian
equal to the idèle norm itself for every additive Haar normalization. -/
theorem tt_adelic_dilation (μ : Measure A) [μ.IsAddHaarMeasure] :
    μ.map (fun x => x * (z⁻¹).val) = ENNReal.ofReal (mellinNorm z) • μ := by
  letI := tt_trace_second (F:=F)
  letI := adelic_sigma F
  let e : A ≃ₜ+ A := {
    toFun := fun x => (z⁻¹).val * x
    invFun := fun x => z.val * x
    left_inv := fun x => by dsimp only; rw [← mul_assoc,Units.mul_inv,one_mul]
    right_inv := fun x => by dsimp only; rw [← mul_assoc,Units.inv_mul,one_mul]
    map_add' := fun _ _ => mul_add _ _ _
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }
  have hm : MeasurableSet (stdBox F) := by
    rw [← line_preimage (∅ : Finset P)]
    exact ((line_meas _) (line_open _).measurableSet).inter (cylinder_open _).measurableSet
  have h : μ.map e (stdBox F) = ENNReal.ofReal (mellinNorm z) * μ (stdBox F) := by
    rw [Measure.map_apply (show Measurable e from e.continuous.measurable) hm]
    exact tt_dilation_box_mass z μ
  obtain ⟨hz,hf⟩ := box_positive F μ
  rw [show (fun x : A => x * (z⁻¹).val) = e from funext fun x => mul_comm _ _,
    measure_eq_sub_vadd (μ.map e) μ hz hf,h,ENNReal.mul_div_cancel_right hz hf]

theorem tt_radial_dilation (η : Measure (FiniteAdeleRing (𝓞 F) F))
    [η.IsAddHaarMeasure] [SigmaFinite η] :
    (ttRadialAdditive η).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive η := by
  letI := tt_trace_chart_haar η
  exact tt_adelic_dilation z _

end QuadraticTwists.Hilbert.Hecke

