import QuadraticTwists.Saddle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The positive-cosine branch in the angular integral of §6 -/
noncomputable section
namespace QuadraticTwists.Saddle.ShortArc
open Real Set MeasureTheory

variable {C T D R ν E L : ℝ} {κ : ℝ → ℝ} {W : ℝ → ℂ}

def term (κ : ℝ → ℝ) (ν C T : ℝ) (W : ℝ → ℂ) (t : ℝ) :=
  (κ (C*cos t/ν) : ℂ) * wave (-ν*t) * W (C*sin t-T)

def angular (κ : ℝ → ℝ) (ν C T : ℝ) (W : ℝ → ℂ) :=
  ∫ t in -π..π, term κ ν C T W t

variable (d : ArcData C T D)

theorem continuous_term (hk : Continuous κ) (hw : Continuous W) :
    Continuous (term κ ν C T W) := by
  unfold term wave
  fun_prop

include d

theorem interior (h : 6*C*R ≤ D^2) {s : ℝ} (hs : s ∈ Icc (-R) R) : 6*C*|s| ≤ D^2 :=
  (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by have := d.pc; positivity)).trans h

theorem gap_ne (h : 6*C*R ≤ D^2) {s : ℝ} (hs : s ∈ Icc (-R) R) :
    gap C T s ≠ 0 :=
  ((half_pos d.pd).trans_le (short d (interior d h hs)).2.1).ne'

theorem jacobian_cont (h : 6*C*R ≤ D^2) :
    ContinuousOn (fun s => 1/gap C T s) (Icc (-R) R) :=
  continuousOn_const.div (by unfold gap; fun_prop) (fun _ hs => gap_ne d h hs)

theorem continuous_main (h : 6*C*R ≤ D^2) (hk : Continuous κ) (hw : Continuous W) :
    ContinuousOn (fun s => integrand κ ν C T s * W s) (Icc (-R) R) := by
  unfold integrand
  refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn (jacobian_cont d h)) ?_) ?_) hw.continuousOn
  · unfold gap; fun_prop
  · unfold wave arc; fun_prop

theorem integrable_main (h : 6*C*R ≤ D^2) (hk : Continuous κ) (hw : Continuous W) :
    IntegrableOn (fun s => integrand κ ν C T s * W s) (Icc (-R) R) :=
  (continuous_main d h hk hw).integrableOn_Icc

theorem substitution (hr : 0 ≤ R) (h : 6*C*R ≤ D^2) (hk : Continuous κ) (hw : Continuous W) :
    (∫ t in arc C T (-R)..arc C T R, term κ ν C T W t) =
      ∫ s in Set.Icc (-R) R, integrand κ ν C T s * W s := by
  have hp : -R ≤ R := by linarith
  have ho (s : ℝ) (hs : s ∈ uIcc (-R) R) :
      HasDerivAt (arc C T) (1/gap C T s) s := by
    rw [uIcc_of_le hp] at hs
    exact derivative d.pc (short d (interior d h hs)).1
  have hc : ContinuousOn (fun s => 1/gap C T s) (uIcc (-R) R) :=
    (uIcc_of_le hp).symm ▸ jacobian_cont d h
  rw [← intervalIntegral.integral_comp_smul_deriv ho hc (continuous_term hk hw),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hp]
  intro s hs
  obtain ⟨h₁,h₂⟩ := inverse_arc d (interior d h hs)
  dsimp only
  rw [Function.comp_apply,Complex.real_smul,term,integrand,h₁,h₂]
  ring

omit d in
theorem left_cos {t : ℝ} (hl : -π ≤ t) (hr : t ≤ -(π/2)) : cos t ≤ 0 := by
  rw [← Real.cos_neg]
  exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])

omit d in
theorem nonzero_cos {t : ℝ} (h : t ∈ Icc (-π) π) (hc : 0 < C) (hn : 0 < ν)
    (hs : ∀ x ≤ 0, κ x = 0) (ht : term κ ν C T W t ≠ 0) :
    t ∈ Icc (-(π/2)) (π/2) := by
  have ht' : 0 < cos t := by
    by_contra! he
    have hκ := hs (C*cos t/ν) (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc.le he) hn.le)
    exact ht (by simp [term,hκ])
  refine ⟨?_,?_⟩
  · by_contra! hh
    exact not_le.mpr ht' (left_cos h.1 hh.le)
  · by_contra! hh
    exact not_le.mpr ht' (cos_nonpos_of_pi_div_two_le_of_le hh.le (by linarith [h.2,pi_pos]))

theorem outside {t : ℝ} (hr : 0 ≤ R) (h : 6*C*R ≤ D^2)
    (ht : t ∈ Icc (-(π/2)) (π/2))
    (he : t ≤ arc C T (-R) ∨ arc C T R ≤ t) : R ≤ |C*sin t-T| := by
  rcases he with hl|hu
  · have h₁ := sin_le_sin_of_le_of_le_pi_div_two ht.1 (arcsin_le_pi_div_two _) hl
    have h₂ := (inverse_arc d (interior d h
      (show -R ∈ Icc (-R) R from ⟨le_rfl,by linarith⟩))).1
    unfold arc at h₂
    linarith [mul_le_mul_of_nonneg_left h₁ d.pc.le,neg_abs_le (C*sin t-T)]
  · have h₁ := sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin _) ht.2 hu
    have h₂ := (inverse_arc d (interior d h
      (show R ∈ Icc (-R) R from ⟨by linarith,le_rfl⟩))).1
    unfold arc at h₂
    linarith [mul_le_mul_of_nonneg_left h₁ d.pc.le,le_abs_self (C*sin t-T)]


theorem bound {t : ℝ} (hr : 0 ≤ R) (h : 6*C*R ≤ D^2) (hn : 0 < ν)
    (hs : ∀ x ≤ 0, κ x = 0) (hb : ∀ x, |κ x| ≤ 1)
    (he : 0 ≤ E) (hw : ∀ s, R ≤ |s| → ‖W s‖ ≤ E)
    (ht : t ∈ Icc (-π) π) (hu : t ≤ arc C T (-R) ∨ arc C T R ≤ t) :
    ‖term κ ν C T W t‖ ≤ E := by
  by_cases ht' : term κ ν C T W t = 0
  · rw [ht',norm_zero]; exact he
  have hf := hw _ (outside d hr h (nonzero_cos ht d.pc hn hs ht') hu)
  rw [term,norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans hf

theorem truncate (hr : 0 ≤ R) (h : 6*C*R ≤ D^2) (hn : 0 < ν)
    (hk : Continuous κ) (hs : ∀ x ≤ 0, κ x = 0) (hb : ∀ x, |κ x| ≤ 1)
    (hc : Continuous W) (he : 0 ≤ E) (hw : ∀ s, R ≤ |s| → ‖W s‖ ≤ E) :
    ‖angular κ ν C T W -
      ∫ s in Icc (-R) R, integrand κ ν C T s * W s‖ ≤ 2*π*E := by
  let f := term κ ν C T W
  let a := arc C T (-R)
  let b := arc C T R
  have ha : -π ≤ a := by
    unfold a arc; linarith [neg_pi_div_two_le_arcsin ((-R+T)/C),pi_pos]
  have hb' : b ≤ π := by
    unfold b arc; linarith [arcsin_le_pi_div_two ((R+T)/C),pi_pos]
  have hab : a ≤ b :=
    arcsin_le_arcsin (div_le_div_of_nonneg_right (by linarith) d.pc.le)
  have hfi (u v : ℝ) : IntervalIntegrable f volume u v :=
    (continuous_term hk hc).intervalIntegrable u v
  have hl (t : ℝ) (ht : t ∈ uIoc (-π) a) : ‖f t‖ ≤ E := by
    rw [uIoc_of_le ha] at ht
    exact bound d hr h hn hs hb he hw ⟨ht.1.le,ht.2.trans (hab.trans hb')⟩ (Or.inl ht.2)
  have hu (t : ℝ) (ht : t ∈ uIoc b π) : ‖f t‖ ≤ E := by
    rw [uIoc_of_le hb'] at ht
    exact bound d hr h hn hs hb he hw ⟨(ha.trans hab).trans ht.1.le,ht.2⟩ (Or.inr ht.1.le)
  have hl' := intervalIntegral.norm_integral_le_of_norm_le_const hl
  have hu' := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hl'
  rw [abs_of_nonneg (sub_nonneg.mpr hb')] at hu'
  have eq : angular κ ν C T W - (∫ t in a..b, f t) =
      (∫ t in -π..a, f t) + ∫ t in b..π, f t := by
    unfold angular
    change (∫ t in -π..π, f t) - _ = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfi (-π) b) (hfi b π),
      ← intervalIntegral.integral_add_adjacent_intervals (hfi (-π) a) (hfi a b)]
    abel
  rw [← substitution d hr h hk hc,eq]
  exact (norm_add_le _ _).trans (by linarith [mul_le_mul_of_nonneg_left hab he])

theorem rapid (hr : 0 ≤ R) (h : 6*C*R ≤ D^2) (hn : 0 < ν)
    (hk : Continuous κ) (hs : ∀ x ≤ 0, κ x = 0) (hb : ∀ x, |κ x| ≤ 1)
    (hc : Continuous W) (he : 0 ≤ E) (j : ℕ)
    (hw : ∀ s, ‖W s‖ ≤ E/(1+|s|)^j) :
    ‖angular κ ν C T W -
      ∫ s in Icc (-R) R, integrand κ ν C T s * W s‖ ≤ 2*π*(E/(1+R)^j) := by
  apply truncate d hr h hn hk hs hb hc (by positivity)
  intro s ht
  exact (hw s).trans (div_le_div_of_nonneg_left he (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _))

omit d

variable {j : ℕ}

theorem major (he : 0 ≤ E) (hw : ∀ s, ‖W s‖ ≤ E/(1+|s|)^(j+2)) (s : ℝ) :
    ‖W s‖ ≤ (E/(1+|s|)^j) * (1+s^2)⁻¹ := by
  apply (hw s).trans
  rw [pow_add,← div_eq_mul_inv,div_div]
  exact div_le_div_of_nonneg_left he (by positivity) (mul_le_mul_of_nonneg_left
    (by nlinarith [sq_abs s,abs_nonneg s]) (by positivity))

theorem integrable_transform (hc : Continuous W) (he : 0 ≤ E)
    (hw : ∀ s, ‖W s‖ ≤ E/(1+|s|)^(j+2)) : Integrable W := by
  apply (integrable_inv_one_add_sq.const_mul E).mono' hc.aestronglyMeasurable
  filter_upwards with s
  exact (major he hw s).trans (mul_le_mul_of_nonneg_right
    (div_le_self he (one_le_pow₀ (by simp))) (by positivity))

theorem moment (hj : 2 ≤ j) (hc : Continuous W) (he : 0 ≤ E)
    (hw : ∀ s, ‖W s‖ ≤ E/(1+|s|)^(j+2)) (R : ℝ) :
    (∫ s in Icc (-R) R, (|s|+s^2)*‖W s‖) ≤ E*π := by
  have hi : IntegrableOn (fun s : ℝ => (|s|+s^2)*‖W s‖) (Icc (-R) R) :=
    (show Continuous (fun s : ℝ => (|s|+s^2)*‖W s‖) by fun_prop).continuousOn.integrableOn_Icc
  have hit := integrable_inv_one_add_sq.const_mul E
  refine (integral_mono hi hit.integrableOn ?_).trans
    ((setIntegral_le_integral hit (Filter.Eventually.of_forall (fun s => by
      change 0 ≤ E*(1+s^2)⁻¹; positivity))).trans_eq ?_)
  · intro s
    have hu : |s|+s^2 ≤ (1+|s|)^j :=
      (show |s|+s^2 ≤ (1+|s|)^2 by nlinarith [sq_abs s,abs_nonneg s]).trans
        (pow_le_pow_right₀ (by simp) hj)
    apply (mul_le_mul_of_nonneg_left (major he hw s) (by positivity : 0 ≤ |s|+s^2)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (1+s^2)⁻¹)
    rw [mul_div_assoc',div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left hu he
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]

theorem linear_tail (hd : 0 < D) (hr : 0 ≤ R) (hb : ∀ x, |κ x| ≤ 1)
    (hc : Continuous W) (he : 0 ≤ E) (hw : ∀ s, ‖W s‖ ≤ E/(1+|s|)^(j+2)) :
    ‖(∫ s in Icc (-R) R, linearized κ ν C T D s * W s) -
      ∫ s : ℝ, linearized κ ν C T D s * W s‖ ≤ ((1/D)*(E/(1+R)^j))*π := by
  have h (s : ℝ) : ‖linearized κ ν C T D s * W s‖ ≤ (1/D)*‖W s‖ := by
    rw [linearized,norm_mul,norm_mul,wave_norm,mul_one,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/D),
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (hb _)) (norm_nonneg _)
  have hi : Integrable (fun s => linearized κ ν C T D s * W s) := by
    refine ((integrable_transform hc he hw).norm.const_mul (1/D)).mono' ?_
      (Filter.Eventually.of_forall h)
    apply Continuous.aestronglyMeasurable
    unfold linearized wave
    fun_prop
  rw [norm_sub_rev,← setIntegral_compl measurableSet_Icc hi]
  let B := 1/D*(E/(1+R)^j)
  have hp : 0 ≤ B := by unfold B; positivity
  have hit := integrable_inv_one_add_sq.const_mul B
  refine (norm_integral_le_of_norm_le hit.integrableOn ?_).trans
    ((setIntegral_le_integral hit (Filter.Eventually.of_forall (fun s => by
      change 0 ≤ B*(1+s^2)⁻¹; positivity))).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with s hs
    have hu : R ≤ |s| := le_of_not_gt (fun h => hs (abs_le.mp h.le))
    refine (h s).trans ((mul_le_mul_of_nonneg_left (major he hw s)
      (by positivity : 0 ≤ 1/D)).trans ?_)
    rw [← mul_assoc]
    unfold B
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left he (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _)) (by positivity)) (by positivity)
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]


variable {U σ x y B : ℝ} {W₁ : ℝ → ℂ}

/-- The positive-cosine integral with the exact main term and both Fourier tails.
This requires only a pointwise bound on W beyond the Fourier inversion pair. -/
theorem asymptotic (g : Geometry C U D L x y) (sg : σ = 1 ∨ σ = -1)
    (hr : 0 ≤ R) (h : 6*C*R ≤ D^2) (hn : 0 < ν)
    (hk : Continuous κ) (hs : ∀ x ≤ 0, κ x = 0) (hb : ∀ x, |κ x| ≤ 1)
    (hB : 0 ≤ B) (hl : ∀ x y, |κ x - κ y| ≤ B*|x-y|)
    (inv : InversePair W W₁) (cut : W₁ (ν/D) = 0 ∨ κ (D/ν) = 1)
    (hj : 2 ≤ j) (hc : Continuous W) (he : 0 ≤ E)
    (hw : ∀ s, ‖W s‖ ≤ E/(1+|s|)^(j+2)) :
    ‖angular κ ν C (2*σ*U) W - ((2*π/D:ℝ):ℂ) * wave (-σ*ν*Projection.phase x y) * W₁ (ν/D)‖ ≤
      2*π*(E/(1+R)^(j+2)) + (cost C D ν B * (E*π) + (1/D*(E/(1+R)^j))*π) := by
  have d' := arcData g sg
  have hi := (show Continuous (fun s : ℝ => (|s|+s^2)*‖W s‖) by
    fun_prop).continuousOn.integrableOn_Icc (a:=-R) (b:=R) (μ:=volume)
  have ht := (show Continuous (fun s => linearized κ ν C (2*σ*U) D s * W s) by
    unfold linearized wave; fun_prop).continuousOn.integrableOn_Icc (a:=-R) (b:=R) (μ:=volume)
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (∫ s in Icc (-R) R, integrand κ ν C (2*σ*U) s * W s) _).trans
    (add_le_add (rapid d' hr h hn hk hs hb hc he (j+2) hw)
      (angular_error g sg h hn hB inv κ cut hb hl (E*π) hi
        (moment hj hc he hw R) (integrable_main d' h hk hc) ht
        (linear_tail d'.pd hr hb hc he hw)))

/-- When the discriminant is small the cutoff and the short interval
are disjoint. In particular this covers a zero discriminant. -/
theorem miss (pC : 0 < C) (hr : 0 ≤ R) (rc : R ≤ C)
    (h : C^2-T^2 < 6*C*R) (hb : ∀ x, |κ x| ≤ 1)
    (hl : ∀ t, κ (C*cos t/ν) ≠ 0 → 9*C*R ≤ (C*cos t)^2)
    (he : 0 ≤ E) (hw : ∀ s, ‖W s‖ ≤ E/(1+|s|)^j) :
    ‖angular κ ν C T W‖ ≤ 2*π*(E/(1+R)^j) := by
  have hu (t : ℝ) (_ : t ∈ uIoc (-π) π) : ‖term κ ν C T W t‖ ≤ E/(1+R)^j := by
    by_cases ht : κ (C*cos t/ν) = 0
    · simp only [term,ht,Complex.ofReal_zero,zero_mul,norm_zero]
      positivity
    have ht' : R ≤ |C*sin t-T| := by
      by_contra! h'
      exact not_le.mpr h (margin pC hr rc h'.le (hl _ ht))
    rw [term,norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (hw _)).trans
      (div_le_div_of_nonneg_left he (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _))
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hu).trans_eq
  rw [abs_of_nonneg (by linarith [pi_pos] : 0 ≤ π - -π)]
  ring

end QuadraticTwists.Saddle.ShortArc
