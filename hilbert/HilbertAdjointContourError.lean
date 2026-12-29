import Mathlib.Data.Real.Pi.Bounds
import HilbertAdjointContourShift
import HilbertAdjointGammaDecay

/-! §29, lines 6950–6959. Quantitative error in the initial Mellin
integral after shifting to a fixed negative abscissa. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex MeasureTheory Set Filter
open scoped Real Topology
set_option maxHeartbeats 1800000

theorem adjoint_left_integrable (a : ℝ) (hl : -1/8 ≤ a) (ha : a < 0) :
    Integrable (fun t : ℝ => ‖Gamma (a+t*I)‖) := by
  let f := fun t : ℝ => ‖Gamma (a+t*I)‖
  have hc : Continuous f := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun t => ?_)
    have h : ∀ m : ℕ, (a:ℂ)+t*I ≠ -m := by
      intro m hm
      have e := congrArg Complex.re hm
      simp at e
      cases m with
      | zero => simp at e; linarith
      | succ m => push_cast at e; linarith [Nat.cast_nonneg (α:=ℝ) m]
    exact (differentiableAt_Gamma _ h).continuousAt.comp
      (f:=fun t : ℝ => (a:ℂ)+t*I) (by fun_prop)
  have bound (t : ℝ) (ht : 12 ≤ |t|) : ‖f t‖ ≤ Real.exp (-|t|/4) := by
    simpa [f] using adjoint_gamma_strip ((a:ℂ)+t*I) (by simpa)
      (by simp; linarith) (by simpa)
  have hp : IntegrableOn f (Ioi 12) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1/4:ℝ) < 0) 12).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 12 < t at ht
    simpa only [abs_of_pos (show 0 < t by linarith),show -t/4 = (-1/4)*t by ring]
      using bound t (ht.le.trans (le_abs_self _))
  have hn : IntegrableOn f (Iic (-12)) := by
    refine (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/4) (-12)).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    change t ≤ -12 at ht
    simpa only [abs_of_neg (show t < 0 by linarith),show - -t/4 = (1/4)*t by ring]
      using bound t ((show 12 ≤ -t by linarith).trans (neg_le_abs _))
  have hu := (hn.union (hc.integrableOn_Icc (a:=-12) (b:=12))).union hp
  rw [show Iic (-12:ℝ) ∪ Icc (-12) 12 ∪ Ioi 12 = univ by
    ext t; simp,integrableOn_univ] at hu
  exact hu

def adjointLeftMass (a : ℝ) := ∫ t : ℝ, ‖Gamma (a+t*I)‖

theorem adjoint_left_bound {a T Y M : ℝ} (hl : -1/8 ≤ a) (ha : a < 0)
    (ht : 0 ≤ T) (hy : 0 < Y) (hm : 0 ≤ M) (F : ℂ → ℂ)
    (bound : ∀ s ∈ Icc a 1 ×ℂ Icc (-T) T, ‖F s‖ ≤ M) :
    ‖∫ t : ℝ in -T..T, F (a+t*I) * (Y:ℂ)^(a+t*I) * Gamma (a+t*I)‖ ≤
      M * Y^a * adjointLeftMass a := by
  let f := fun t : ℝ => M * Y^a * ‖Gamma (a+t*I)‖
  have hi : Integrable f := (adjoint_left_integrable a hl ha).const_mul _
  rw [intervalIntegral.integral_of_le (neg_le_self ht)]
  refine (norm_integral_le_of_norm_le (hi.integrableOn (s:=Ioc (-T) T)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    have h : (a:ℂ)+t*I ∈ Icc a 1 ×ℂ Icc (-T) T := by
      simpa only [mem_reProdIm,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,
        add_im,mul_I_im,zero_add] using And.intro
          (show a ∈ Icc a 1 from ⟨le_rfl,by linarith⟩) (show t ∈ Icc (-T) T from ⟨ht'.1.le,ht'.2⟩)
    rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bound _ h)
      (Real.rpow_nonneg hy.le _)) (norm_nonneg _)
  refine (setIntegral_le_integral hi (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · unfold f; positivity
  rw [adjointLeftMass,← integral_const_mul]

theorem adjoint_contour_algebra (U V R L P N Z : ℂ)
    (eq : U - V + I * R - I * L = 2 * π * I * Z) :
    ‖(1/(2*π):ℝ) • (P + (R + N)) - Z‖ ≤ ‖P‖ + ‖N‖ + (‖U‖ + ‖V‖) + ‖L‖ := by
  have h : (1/(2*π):ℝ) • (P + (R + N)) - Z =
      (1/(2*π):ℝ) • (P + N + I * (U - V) + L) := by
    rw [Complex.real_smul,Complex.real_smul,ofReal_div,ofReal_one,ofReal_mul,ofReal_ofNat]
    have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hπ]
    linear_combination -I * eq + (R - L - 2 * π * Z) * Complex.I_sq
  rw [h,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three])).trans ?_
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
  rw [norm_mul,norm_I,one_mul]
  exact norm_sub_le _ _

theorem adjoint_contour_bound {a T Y M B : ℝ} (hl : -1/8 ≤ a) (ha : a < 0)
    (ht : 12 ≤ T) (hy : 1 ≤ Y) (hm : 0 ≤ M) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Icc a 1 ×ℂ Icc (-T) T))
    (bound : ∀ s ∈ Icc a 1 ×ℂ Icc (-T) T, ‖F s‖ ≤ M)
    (tail : ∀ t : ℝ, T ≤ |t| → ‖F (1+t*I)‖ ≤ B) :
    let g := fun s : ℂ => F s * (Y:ℂ)^s * Gamma s
    let f := fun t : ℝ => g (1+t*I)
    Integrable f →
    ‖(1/(2*π):ℝ) • (∫ t, f t) - F 0‖ ≤
      8 * B * Y * Real.exp (-T/4) + 2 * (M * Y * Real.exp (-T/4) * |1-a|) +
        M * Y^a * adjointLeftMass a := by
  intro g f hi
  have hp : 0 < T := by linarith
  have hs := adjoint_finite_contour_shift (by linarith : -1 < a) ha hp
    (by linarith : 0 < Y) hF
  have he : (∫ t, f t) = (∫ t in Ioi T, f t) +
      ((∫ t in -T..T, f t) + ∫ t in Iic (-T), f t) := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      sub_add_cancel,← integral_add_compl (measurableSet_Ioi (a:=T)) hi,compl_Ioi]
  rw [he]
  refine (adjoint_contour_algebra _ _ _ _ _ _ _ hs).trans ?_
  refine add_le_add (add_le_add ?_ ?_) (adjoint_left_bound hl ha hp.le (by linarith) hm F bound)
  · simpa only [ofReal_one] using adjoint_gamma_tails 1 (by norm_num) le_rfl T ht Y hy
      (fun t => F (1+t*I)) B tail
  have edge (t : ℝ) (h : |t| = T) :
      ‖∫ x : ℝ in a..1, g (x+t*I)‖ ≤ M * Y * Real.exp (-T/4) * |1-a| := by
    have e := adjoint_gamma_horizontal a 1 hl (by linarith) le_rfl t (by rwa [h]) Y hy
      (fun x => F (x+t*I)) M (fun x hx => bound _ (by
        simpa [mem_reProdIm] using And.intro hx (abs_le.mp h.le)))
    rw [h] at e
    exact e
  rw [two_mul]
  exact add_le_add (edge (-T) (by rw [abs_neg,abs_of_pos hp])) (edge T (abs_of_pos hp))

def adjointContourError (a δ K : ℝ) : ℝ :=
  (8 + 2 * |1-a|) * K^(-(1:ℝ)) + K^(δ+a/16) * adjointLeftMass a

theorem adjoint_contour_error_zero (a δ : ℝ) (hδ : δ < -a/16) :
    Tendsto (adjointContourError a δ) atTop (𝓝 0) := by
  have p := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)).const_mul (8+2*|1-a|)
  have q := (tendsto_rpow_neg_atTop (show 0 < -(δ+a/16) by linarith)).mul_const (adjointLeftMass a)
  simpa only [neg_neg,mul_zero,zero_mul,add_zero,adjointContourError] using p.add q

theorem adjoint_contour_uniform {a : ℝ} (hl : -1/8 ≤ a) (ha : a < 0)
    (δ c : ℝ) (hδ : δ < -a/16) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℝ in atTop,
      let T := (Real.log K)^2
      let Y := K^(1/16:ℝ)
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Icc a 1 ×ℂ Icc (-T) T) →
      (∀ s ∈ Icc a 1 ×ℂ Icc (-T) T, ‖F s‖ ≤ K^δ) →
      (∀ t : ℝ, T ≤ |t| → ‖F (1+t*I)‖ ≤ K^c) →
      let f := fun t : ℝ => F (1+t*I) * (Y:ℂ)^((1:ℂ)+t*I) * Gamma (1+t*I)
      Integrable f → ‖(1/(2*π):ℝ) • (∫ t, f t) - F 0‖ < ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*(c+1/16+1))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*(δ+1/16+1))),
    (adjoint_contour_error_zero a δ hδ).eventually (gt_mem_nhds he)] with K hk ht hc hd small
  intro T Y F hF bound tail f hi
  have hp : 0 < K := by linarith
  have hT : 12 ≤ T := by unfold T; nlinarith
  have hY : 1 ≤ Y := Real.one_le_rpow hk (by norm_num)
  refine (adjoint_contour_bound hl ha hT hY (by positivity : 0 ≤ K^δ)
    F hF bound tail hi).trans_lt (lt_of_le_of_lt ?_ small)
  have e : K^δ * Y^a = K^(δ+a/16) := by
    rw [show Y = _ from rfl,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    congr 1
    ring
  rw [e,adjointContourError,add_mul]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (adjoint_gamma_log_height hk c 1 hc) (by norm_num : (0:ℝ) ≤ 8)
  · simpa only [mul_assoc,mul_comm |1-a|] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (adjoint_gamma_log_height hk δ 1 hd) (abs_nonneg (1-a)))
        (by norm_num : (0:ℝ) ≤ 2)

end QuadraticTwists.Hilbert.Hecke
