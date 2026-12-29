import Mathlib.Analysis.Complex.CauchyIntegral
import HilbertTTGoodMellin
import HilbertMixedSelfDual
import HilbertMixedJacobian
import HilbertMixedStageValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! §26, 5961–5969. Normalize the bad-place Mellin transform using
multiplicative unit mass one and self-dual additive measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter
open scoped Classical ENNReal Topology
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal
local notation "d" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "D" => differentScale d w
local notation "χ" => mixedTraceChar w

theorem tt_local_dilation (a : K) (ha : a ≠ 0) :
    ENNReal.ofReal ‖a‖ • (μ).map (a * ·) = μ := by
  have hn := norm_pos_iff.mpr ha
  have hp : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hb : (μ).real (Metric.closedBall (0:K) ‖a‖⁻¹) = ‖a‖⁻¹ := by
    by_cases h : ‖a‖ ≤ 1
    · obtain ⟨n,he⟩ := integral_order w a h ha
      rw [he,Real.rpow_neg hp.le,Real.rpow_natCast,inv_inv,large_radius]
    obtain ⟨n,he⟩ := integral_order w a⁻¹ (by
      rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le) (inv_ne_zero ha)
    rw [norm_inv,Real.rpow_neg hp.le,Real.rpow_natCast] at he
    rw [he,tiny_radius]
  let p : K →+ K := AddMonoidHom.mulLeft a
  have hm : Measurable p := (continuous_const.mul continuous_id).measurable
  have hl (y : K) : ∃ x ∈ (⊤ : AddSubgroup K), p x = y :=
    ⟨a⁻¹*y,AddSubgroup.mem_top _,mul_inv_cancel_left₀ ha y⟩
  let W := Metric.closedBall (0:K) 1
  have hw : (μ) W = 1 := by unfold W; rw [← integral_ball,unit_mass]
  have hpre : p ⁻¹' W ∩ (↑(⊤ : AddSubgroup K) : Set K) =
      Metric.closedBall (0:K) ‖a‖⁻¹ := by
    rw [AddSubgroup.coe_top,Set.inter_univ]
    ext x
    change a*x ∈ Metric.closedBall (0:K) 1 ↔ _
    rw [Metric.mem_closedBall,Metric.mem_closedBall,dist_zero_right,dist_zero_right,norm_mul,
      ← le_div_iff₀' hn,one_div]
  have hp' : (ENNReal.ofReal ‖a‖ • μ) (p ⁻¹' W ∩ (↑(⊤ : AddSubgroup K) : Set K)) =
      (μ) W := by
    rw [hw,hpre,Measure.smul_apply,smul_eq_mul,← ofReal_measureReal
      (isCompact_closedBall _ _).measure_ne_top,hb,← ENNReal.ofReal_mul hn.le,
      mul_inv_cancel₀ hn.ne',ENNReal.ofReal_one]
  have h := haar_projection (ENNReal.ofReal ‖a‖ • μ) μ ⊤ p hm hl W
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero) ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    (by simp [hw]) (by simp [hw]) hp'
  rw [AddSubgroup.coe_top,Measure.restrict_univ] at h
  exact (Measure.map_smul _ _ _).symm.trans h.map_eq

def ttTorusDensity (x : K) : ℝ≥0∞ := ENNReal.ofReal ((1-q⁻¹)⁻¹ * ‖x‖⁻¹)

theorem tt_density_inv (a : K) (ha : a ≠ 0) :
    MeasurePreserving (a * ·) ((μ).withDensity (ttTorusDensity w)) ((μ).withDensity (ttTorusDensity w)) := by
  have hf : Measurable (ttTorusDensity w) := by unfold ttTorusDensity; fun_prop
  have hm : Measurable (a * · : K → K) := measurable_const_mul a
  refine ⟨hm,?_⟩
  ext1 s hs
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs]
  conv_rhs => rw [← tt_local_dilation w a ha]
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,setLIntegral_map hs hf hm,
    ← lintegral_const_mul _ (f := fun x => ttTorusDensity w (a*x)) (hf.comp hm)]
  apply lintegral_congr
  intro x
  unfold ttTorusDensity
  rw [← ENNReal.ofReal_mul (norm_nonneg a),norm_mul,mul_inv,mul_left_comm,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr ha)]

theorem tt_density_mass : ((μ).withDensity (ttTorusDensity w)) (unitShell w) = 1 := by
  have hq : 1 < q := by exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hz := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have he : (μ).real (unitShell w) = 1-q⁻¹ := by
    rw [shell_diff,measureReal_diff (Metric.closedBall_subset_closedBall (inv_lt_one_of_one_lt₀ hq).le)
      Metric.isClosed_closedBall.measurableSet (isCompact_closedBall _ _).measure_lt_top.ne,
      unit_radius,small_radius]
  have ht : (μ) (unitShell w) ≠ ∞ := by
    rw [shell_diff]
    exact (measure_mono Set.diff_subset).trans_lt (isCompact_closedBall _ _).measure_lt_top |>.ne
  rw [withDensity_apply _ (shell_meas w)]
  have h : ttTorusDensity w =ᵐ[(μ).restrict (unitShell w)] fun _ => ENNReal.ofReal (1-q⁻¹)⁻¹ := by
    filter_upwards [ae_restrict_mem (shell_meas w)] with x hx
    rw [ttTorusDensity,show ‖x‖ = 1 from hx,inv_one,mul_one]
  rw [lintegral_congr_ae h,lintegral_const,Measure.restrict_apply_univ,← ofReal_measureReal ht,
    he,← ENNReal.ofReal_mul (inv_pos.mpr hz).le,inv_mul_cancel₀ hz.ne',ENNReal.ofReal_one]

def ttBadFourier (f : K → ℂ) (x : K) : ℂ :=
  ∫ u, f u * χ (u*x) ∂(D • μ)

def ttBadFactor (ν : Measure K) (f : K → ℂ) (s : ℂ) : ℂ :=
  (1-(q:ℂ)^(-(1+s))) * ∫ x, ttBadFourier w f x * (‖x‖:ℂ)^(1+s) ∂ν

theorem tt_bad_inversion (f : K → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    (∫ x, ttBadFourier w f x ∂(D • μ)) = f 0 := by
  have h := mixed_self_dual w f hf hc 0
  have ht : χ 0 = 1 := (mixed_trace_exact w).trivial _ (by rw [norm_zero]; positivity)
  simp only [zero_mul,ht,mul_one] at h
  rw [integral_smul_measure,← integral_neg_eq_self (ttBadFourier w f)]
  rw [integral_smul_measure] at h
  simpa only [ttBadFourier,mul_neg,neg_mul] using h

theorem tt_bad_value_density (f : K → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ttBadFactor w ((μ).withDensity (ttTorusDensity w)) f 0 =
      (Real.sqrt (q^(d w)) : ℂ) * f 0 := by
  have hq : 1 < q := by exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  have hz := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hm : Measurable (ttTorusDensity w) := by unfold ttTorusDensity; fun_prop
  have ht : ∀ᵐ x ∂μ, ttTorusDensity w x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h := tt_bad_inversion w f hf hc
  rw [integral_smul_measure,Complex.real_smul,differentScale,
    ENNReal.toReal_ofReal (by positivity),Complex.ofReal_inv] at h
  have hzero : (μ) ({0} : Set K) = 0 := by
    have hs : (μ) ({0} : Set K) ≠ ∞ := isCompact_singleton.measure_ne_top
    suffices h0 : ((μ) ({0} : Set K)).toReal = 0 from ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hs
    apply le_antisymm _ ENNReal.toReal_nonneg
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ hq)
    apply ge_of_tendsto' hlim
    intro n
    rw [inv_pow,← tiny_radius w]
    exact ENNReal.toReal_mono (isCompact_closedBall _ _).measure_ne_top
      (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity))))
  have he : ∀ᵐ x ∂μ, (ttTorusDensity w x).toReal • (ttBadFourier w f x * (‖x‖:ℂ)) =
      ((↑(1-q⁻¹ : ℝ)):ℂ)⁻¹ * ttBadFourier w f x := by
    have hne : ∀ᵐ x ∂μ, x ≠ (0:K) := by rw [ae_iff]; simpa using hzero
    filter_upwards [hne] with x hx
    have hn : (‖x‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    rw [ttTorusDensity,ENNReal.toReal_ofReal (by positivity),Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_inv]
    rw [mul_assoc,mul_left_comm _ (ttBadFourier w f x),inv_mul_cancel₀ hn,mul_one]
  rw [ttBadFactor,add_zero,Complex.cpow_neg_one,integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [Complex.cpow_one]
  rw [integral_congr_ae he,integral_const_mul,
    ← show ((↑(1-q⁻¹ : ℝ)):ℂ) = 1-(q:ℂ)⁻¹ by push_cast; rfl,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hz.ne'),← h,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos hp _)).ne')]

theorem tt_bad_value (ν : Measure (fieldAt w)ˣ) [ν.IsHaarMeasure]
    (mass : ν (Units.val ⁻¹' unitShell w) = 1)
    (f : K → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ttBadFactor w (ν.map Units.val) f 0 = (Real.sqrt (q^(d w)) : ℂ) * f 0 := by
  rw [← tt_bad_value_density w f hf hc]
  let g := fun x : K => ttBadFourier w f x * (‖x‖:ℂ)^(1+(0:ℂ))
  have he (m : Measure K) : (∫ x, g x ∂m) = ∫ x in ({0}:Set K)ᶜ, g x ∂m := by
    rw [← integral_indicator (measurableSet_singleton (0:K)).compl]
    congr 1
    funext x
    by_cases hx : x = 0 <;> simp [hx,g]
  unfold ttBadFactor
  rw [he,he ((μ).withDensity (ttTorusDensity w)),mixed_field_identification w ν mass _
    (tt_density_inv w) (tt_density_mass w)]

theorem tt_bad_fourier_data (f : K → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    Continuous (ttBadFourier w f) ∧ ∃ j R : ℕ,
      (∀ x : K, ‖x‖ ≤ (q^j)⁻¹ → ttBadFourier w f x = ttBadFourier w f 0) ∧
      (∀ x : K, q^R < ‖x‖ → ttBadFourier w f x = 0) := by
  have hq : 1 < q := by exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  obtain ⟨C,hC⟩ := hc.bddAbove_image (continuous_norm.continuousOn)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt C hq
  have eq (y z : K) (hz : ‖z-y‖ ≤ (q^j)⁻¹) : ttBadFourier w f z = ttBadFourier w f y := by
    unfold ttBadFourier
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    by_cases hu : f u = 0
    · rw [hu,zero_mul,zero_mul]
    have he : χ (u*(z-y)) = 1 := (mixed_trace_exact w).trivial _ (by
      rw [norm_mul]
      have h1 : ‖u‖ ≤ q^j := (hC ⟨u,subset_tsupport f hu,rfl⟩).trans hj.le
      exact (mul_le_mul h1 hz (norm_nonneg _) (pow_pos hp j).le).trans
        (by rw [mul_inv_cancel₀ (pow_pos hp j).ne']; exact one_le_pow₀ hq.le))
    have e := mixed_trace_char_add w (u*(z-y)) (u*y)
    rw [← mul_add,sub_add_cancel,he,one_mul] at e
    rw [e]
  obtain ⟨r,hr⟩ := uniform_mask w f hf hc
  refine ⟨IsLocallyConstant.continuous ?_,j,d w+r,
    fun x hx => eq 0 x (by simpa using hx),?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [Metric.closedBall_mem_nhds y (inv_pos.mpr (pow_pos hp j))] with z hz
    exact eq y z (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)
  intro x hx
  have h := mixed_trace_support w f r hr (-x) (by rwa [norm_neg])
  simp only [inverseMask,neg_mul,mul_neg,neg_neg] at h
  rw [ttBadFourier,integral_smul_measure,h,smul_zero]

def ttBadShell (f : K → ℂ) (k : ℤ) (x : K) : ℂ :=
  (mixedRadialShell w k).indicator (ttBadFourier w f) x

theorem tt_bad_shell_expansion (f : K → ℂ) {j R : ℕ}
    (hj : ∀ x : K, ‖x‖ ≤ (q^j)⁻¹ → ttBadFourier w f x = ttBadFourier w f 0)
    (hr : ∀ x : K, q^R < ‖x‖ → ttBadFourier w f x = 0) (s : ℂ) (x : K) :
    ttBadFourier w f x * (‖x‖:ℂ)^(1+s) =
      (ttBadFourier w f 0 / (↑(q^j):ℂ)) * ttBallMellin w s j x +
      ∑ k ∈ Ioc (-(j:ℤ)) (R:ℤ), ttBadShell w f k x * (↑(q^k):ℂ)^(1+s) := by
  have hq : 1 < q := by exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  have hm : StrictMono (fun k : ℤ => q^k) := by
    intro a b hab
    dsimp only
    rw [← Real.rpow_intCast,← Real.rpow_intCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by exact_mod_cast hab)
  have hn : (↑(q^j):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hp j).ne'
  have hmem (k : ℤ) (hk : k ∈ Ioc (-(j:ℤ)) (R:ℤ)) (hx : x ∈ mixedRadialShell w k) :
      (q^j)⁻¹ < ‖x‖ ∧ ‖x‖ ≤ q^R := by
    rw [show ‖x‖ = q^k from hx,← zpow_natCast,← zpow_neg,← zpow_natCast]
    exact ⟨hm (mem_Ioc.mp hk).1,hm.monotone (mem_Ioc.mp hk).2⟩
  unfold ttBallMellin
  by_cases h : ‖x‖ ≤ (q^j)⁻¹
  · rw [if_pos h,hj _ h,← mul_assoc,div_mul_cancel₀ _ hn]
    rw [sum_eq_zero,add_zero]
    intro k hk
    rw [ttBadShell,Set.indicator_of_not_mem (fun hx => not_lt_of_ge h (hmem k hk hx).1),zero_mul]
  rw [if_neg h,zero_mul,mul_zero,zero_add]
  by_cases hx : q^R < ‖x‖
  · rw [hr _ hx,zero_mul]
    symm
    refine sum_eq_zero fun k hk => ?_
    rw [ttBadShell,Set.indicator_of_not_mem (fun he => not_lt_of_ge (hmem k hk he).2 hx),zero_mul]
  obtain ⟨_,hd,hc⟩ := mixed_radial_shells w
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (pow_pos hp j)).trans (lt_of_not_ge h))
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ k, mixedRadialShell w k by rw [hc]; exact hx0)
  have he : ‖x‖ = q^k := hk
  have hki : k ∈ Ioc (-(j:ℤ)) (R:ℤ) := by
    rw [mem_Ioc,← hm.lt_iff_lt,← hm.le_iff_le]
    simp only [zpow_neg,zpow_natCast,← he]
    exact ⟨lt_of_not_ge h,le_of_not_gt hx⟩
  rw [sum_eq_single_of_mem k hki]
  · rw [ttBadShell,Set.indicator_of_mem hk,he]
  intro i _ hi
  rw [ttBadShell,Set.indicator_of_not_mem (fun h' => Set.disjoint_left.mp (hd hi) h' hk),zero_mul]

def ttBadExtension (f : K → ℂ) (j R : ℕ) (s : ℂ) : ℂ :=
  (ttBadFourier w f 0 / (↑(q^j):ℂ)) * Complex.exp ((-(j:ℂ) * Real.log q) * s) +
    (1-(q:ℂ)^(-(1+s))) *
      ∑ k ∈ Ioc (-(j:ℤ)) (R:ℤ), (∫ x, ttBadShell w f k x ∂(μ).withDensity (ttTorusDensity w)) *
        (↑(q^k):ℂ)^(1+s)

theorem tt_bad_extension_diff (f : K → ℂ) (j R : ℕ) :
    Differentiable ℂ (ttBadExtension w f j R) := by
  have hp : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  intro s
  have ht : DifferentiableAt ℂ (fun z => 1+z) s :=
    (differentiableAt_const _).add differentiableAt_id
  unfold ttBadExtension
  apply DifferentiableAt.add
  · fun_prop
  apply DifferentiableAt.mul
  · exact (differentiableAt_const _).sub
      (ht.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hp.ne')))
  apply DifferentiableAt.sum
  intro k _
  exact (differentiableAt_const _).mul
    (ht.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (zpow_pos hp k).ne')))

theorem tt_bad_extension_eq (f : K → ℂ) (hc : Continuous (ttBadFourier w f)) {j R : ℕ}
    (hj : ∀ x : K, ‖x‖ ≤ (q^j)⁻¹ → ttBadFourier w f x = ttBadFourier w f 0)
    (hr : ∀ x : K, q^R < ‖x‖ → ttBadFourier w f x = 0)
    (s : ℂ) (hs : 0 < (1+s).re) :
    let ν := (μ).withDensity (ttTorusDensity w)
    Integrable (fun x => ttBadFourier w f x * (‖x‖:ℂ)^(1+s)) ν ∧
    ttBadFactor w ν f s = ttBadExtension w f j R s := by
  intro ν
  have hi (k : ℤ) : Integrable (ttBadShell w f k) ν := by
    have hK : IsCompact (mixedRadialShell w k) := by
      simpa [mixedRadialShell,Metric.sphere,dist_zero_right] using isCompact_sphere (0:K) (q^k)
    haveI : IsFiniteMeasure (ν.restrict (mixedRadialShell w k)) :=
      isFiniteMeasure_restrict.mpr (by
        rw [show ν (mixedRadialShell w k) = 1 from
          mixed_radial_mass w _ (tt_density_inv w) (tt_density_mass w) k]
        exact ENNReal.one_ne_top)
    obtain ⟨C,hC⟩ := hK.bddAbove_image hc.norm.continuousOn
    apply IntegrableOn.integrable_indicator _ hK.measurableSet
    exact (integrable_const C).mono hc.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact (hC ⟨x,hx,rfl⟩).trans (le_abs_self _))
  have ht := fun k (_ : k ∈ Ioc (-(j:ℤ)) (R:ℤ)) => (hi k).mul_const ((↑(q^k):ℂ)^(1+s))
  obtain ⟨hB,hI⟩ := tt_ball_mellin w _ (tt_density_inv w) (tt_density_mass w) s hs j
  have hA := hB.const_mul (ttBadFourier w f 0 / (↑(q^j):ℂ))
  have hS := integrable_finset_sum _ ht
  unfold ttBadFactor
  simp_rw [tt_bad_shell_expansion w f hj hr s]
  refine ⟨hA.add hS,?_⟩
  rw [integral_add hA hS,integral_const_mul,integral_finset_sum _ ht,ttBadExtension]
  simp_rw [integral_mul_const]
  have hq : 1 < q := by exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hn : 1-(q:ℂ)^(-(1+s)) ≠ 0 := sub_ne_zero.mpr (by
    intro e
    have h : ‖(q:ℂ)^(-(1+s))‖ < 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
    rw [← e,norm_one] at h
    exact lt_irrefl _ h)
  unfold ν
  rw [hI,mul_add]
  congr 1
  rw [← mul_assoc _ _ ((1-(q:ℂ)^(-(1+s)))⁻¹),mul_comm (1-(q:ℂ)^(-(1+s))),
    mul_assoc,inv_mul_cancel₀ hn,mul_one]

theorem tt_bad_normalized (f : K → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure (fieldAt w)ˣ) [ν.IsHaarMeasure],
      ν (Units.val ⁻¹' unitShell w) = 1 →
      AnalyticAt ℂ (ttBadFactor w (ν.map Units.val) f) 0 ∧
      ttBadFactor w (ν.map Units.val) f 0 = (Real.sqrt (q^(d w)) : ℂ) * f 0 ∧
      ‖deriv (ttBadFactor w (ν.map Units.val) f) 0‖ ≤ C := by
  obtain ⟨ht,j,R,hj,hr⟩ := tt_bad_fourier_data w f hf hc
  refine ⟨‖deriv (ttBadExtension w f j R) 0‖,norm_nonneg _,?_⟩
  intro ν _ mass
  have hh : ttBadFactor w (ν.map Units.val) f =ᶠ[𝓝 0] ttBadExtension w f j R := by
    have hlim : Continuous (fun s : ℂ => (1+s).re) := by fun_prop
    filter_upwards [hlim.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1+(0:ℂ)).re))]
      with s hs
    change 0 < (1+s).re at hs
    rw [← (tt_bad_extension_eq w f ht hj hr s hs).2]
    let g := fun x : K => ttBadFourier w f x * (‖x‖:ℂ)^(1+s)
    have he (m : Measure K) : (∫ x, g x ∂m) = ∫ x in ({0}:Set K)ᶜ, g x ∂m := by
      rw [← integral_indicator (measurableSet_singleton (0:K)).compl]
      congr 1
      funext x
      have hn : 1+s ≠ 0 := by intro e; rw [e] at hs; exact lt_irrefl _ hs
      by_cases hx : x = 0 <;> simp [hx,g,Complex.zero_cpow hn]
    unfold ttBadFactor
    rw [he,he ((μ).withDensity (ttTorusDensity w)),mixed_field_identification w ν mass _
      (tt_density_inv w) (tt_density_mass w)]
  exact ⟨((tt_bad_extension_diff w f j R).analyticAt 0).congr hh.symm,
    tt_bad_value w ν mass f hf hc,le_of_eq (congrArg norm hh.deriv_eq)⟩

end QuadraticTwists.Hilbert.Hecke
