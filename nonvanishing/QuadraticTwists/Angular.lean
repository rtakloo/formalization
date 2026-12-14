import QuadraticTwists.Kernel
import QuadraticTwists.Saddle
import QuadraticTwists.DoubleBasic

/-! # Angular and radial coordinates for a retained Poisson integral in §§5–6 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Angular
open Real Set MeasureTheory Saddle
open Petersson (bessel order)
open Complement (Vr)
open Kernel (F)
open scoped ContDiff

def angular (ν : ℕ) (a t : ℝ) := wave (a*sin t - ν*t)

theorem paired (ν : ℕ) (a t : ℝ) :
    angular ν a (-t) + angular ν a t = 2 * (Real.cos ((ν:ℝ)*t-a*sin t):ℂ) := by
  have he : a*sin (-t) - (ν:ℝ)*(-t) = (ν:ℝ)*t-a*sin t := by rw [sin_neg]; ring
  have hf : a*sin t - (ν:ℝ)*t = -((ν:ℝ)*t-a*sin t) := by ring
  unfold angular wave
  rw [he,hf]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,sin_neg,cos_neg,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat] <;> ring

theorem full_angle (ν : ℕ) (a : ℝ) :
    (∫ t in -π..π, angular ν a t) = 2*(π:ℂ)*(bessel ν a:ℂ) := by
  have hc : Continuous (angular ν a) := by unfold angular wave; fun_prop
  have hn : Continuous (fun t => angular ν a (-t)) := hc.comp continuous_neg
  have he := intervalIntegral.integral_comp_neg (angular ν a) (a := 0) (b := π)
  rw [neg_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
      (hc.intervalIntegrable 0 π),← he,← intervalIntegral.integral_add
      (hn.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  simp_rw [paired]
  rw [intervalIntegral.integral_const_mul,bessel,intervalIntegral.integral_of_le pi_pos.le,
    integral_complex_ofReal,intervalIntegral.integral_of_le pi_pos.le,Complex.ofReal_div]
  have h : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring

def X (M w z : ℝ) := M*w*exp z
def Y (N w z : ℝ) := N*w*exp (-z)
def jac (M N w : ℝ) := 2*M*N*w

theorem xy (M N w z : ℝ) : X M w z * Y N w z = M*N*w^2 := by
  rw [X,Y,exp_neg]
  field_simp
  ring

theorem jac_scale {M N w : ℝ} (hm : 0 < M) (hn : 0 < N) (hw : 0 < w) (z : ℝ) :
    jac M N w / √(X M w z * Y N w z) = 2*√(M*N) := by
  rw [xy,Real.sqrt_mul (mul_pos hm hn).le, Real.sqrt_sq hw.le,jac]
  rw [div_eq_iff (by positivity)]
  linear_combination -2*w*(Real.sq_sqrt (mul_pos hm hn).le)

theorem bessel_scale {M N w v : ℝ} (hm : 0 < M) (hn : 0 < N) (hw : 0 < w)
    (hv : 0 < v) (z c : ℝ) :
    4*π*√(v*X M w z*Y N w z)/c = w*(4*π*√(v*M*N)/c) := by
  rw [mul_assoc v,xy,← mul_assoc v,mul_assoc v M N,Real.sqrt_mul (by positivity),Real.sqrt_sq hw.le]
  ring


def down (M N x z : ℝ) := N / M * x * exp (-2*z)

section
variable {M N x : ℝ} (hm : 0 < M) (hn : 0 < N) (hx : 0 < x)
include hm hn hx

theorem down_range : down M N x '' univ = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨z,_,rfl⟩
    exact show 0 < down M N x z by unfold down; positivity
  · intro hy
    have hy' : 0 < y := hy
    refine ⟨-Real.log (y / (N / M * x)) / 2,mem_univ _,?_⟩
    rw [down,show -2 * (-Real.log (y / (N / M * x)) / 2) = Real.log (y / (N / M * x))
      by ring,exp_log (by positivity)]
    field_simp
    ring

theorem down_inj : InjOn (down M N x) univ := by
  intro a _ b _ h
  unfold down at h
  have he := exp_injective (mul_left_cancel₀ (by positivity : N/M*x ≠ 0) h)
  linarith

omit hm hn hx in
theorem down_diff (z : ℝ) :
    HasDerivWithinAt (down M N x) (-(2*down M N x z)) univ z := by
  unfold down
  apply HasDerivAt.hasDerivWithinAt
  convert ((((hasDerivAt_id' z).const_mul (-2:ℝ)).exp).const_mul (N/M*x)) using 1
  ring

theorem down_abs (z : ℝ) : |-(2*down M N x z)| = 2*down M N x z := by
  rw [abs_neg,abs_of_pos (by unfold down; positivity)]

theorem substitute (g : ℝ → ℂ) :
    (∫ y in Ioi (0:ℝ), g y) = ∫ z, (2*down M N x z) • g (down M N x z) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f' := fun z => -(2*down M N x z)) (fun z _ => down_diff z)
    (down_inj hm hn hx) g
  simpa only [down_range hm hn hx,setIntegral_univ,down_abs hm hn hx] using h

theorem sub_integrable (g : ℝ → ℂ) (h : IntegrableOn g (Ioi 0)) :
    Integrable (fun z => (2*down M N x z) • g (down M N x z)) := by
  rw [← down_range hm hn hx] at h
  have h' := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (f' := fun z => -(2*down M N x z)) (fun z _ => down_diff z)
    (down_inj hm hn hx) g).mp h
  simpa only [integrableOn_univ,down_abs hm hn hx] using h'

theorem sub_norm (g : ℝ → ℂ) :
    (∫ z, ‖(2*down M N x z) • g (down M N x z)‖) = ∫ y in Ioi (0:ℝ), ‖g y‖ := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f' := fun z => -(2*down M N x z)) (fun z _ => down_diff z)
    (down_inj hm hn hx) (fun y => ‖g y‖)
  simpa only [down_range hm hn hx,setIntegral_univ,norm_smul,Real.norm_eq_abs,abs_neg,
    smul_eq_mul] using h.symm

end

/-- Change to x = M w exp z, y = N w exp(−z). The intermediate
integral has both coordinates x and z before changing x to w. -/
theorem radial {M N : ℝ} (hm : 0 < M) (hn : 0 < N)
    (g : ℝ × ℝ → ℂ) (hg : Measurable g) (hi : Integrable g) :
    (∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), g (x,y)) =
      ∫ z : ℝ, ∫ w in Ioi (0:ℝ), jac M N w • g (X M w z,Y N w z) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hi' : Integrable g (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact hi.restrict
  let f := fun x z => (2*down M N x z) • g (x,down M N x z)
  have hmeas : Measurable (Function.uncurry f) := by
    have hd : Measurable (fun p : ℝ × ℝ => down M N p.1 p.2) := by
      unfold down
      fun_prop
    exact (measurable_const.mul hd).smul (hg.comp (measurable_fst.prodMk hd))
  have hg' := (integrable_prod_iff hi'.aestronglyMeasurable).mp hi'
  have hf : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,hg'.1] with x hx h
      exact sub_integrable hm hn hx (fun y => g (x,y)) h
    · apply hg'.2.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (sub_norm hm hn hx (fun y => g (x,y))).symm
  trans ∫ x in Ioi (0:ℝ), ∫ z, f x z
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact substitute hm hn hx (fun y => g (x,y))
  rw [integral_integral_swap hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  have hp : 0 < M*exp z := by positivity
  have he := integral_comp_mul_left_Ioi (fun x => f x z) 0 hp
  rw [mul_zero] at he
  dsimp only [μ] at he ⊢
  rw [← smul_inv_smul₀ hp.ne' (∫ x in Ioi (0:ℝ), f x z),← he,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  have hy : down M N (M*exp z*w) z = Y N w z := by
    rw [down,Y,show (-2:ℝ)*z = -z + -z by ring,exp_add,exp_neg]
    field_simp
    ring
  dsimp only [f]
  rw [hy,smul_smul]
  congr 1
  · unfold Y jac
    rw [exp_neg]
    field_simp
    ring
  · rw [X,mul_right_comm M (exp z) w]


def character (c q : ℕ) (a b : ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (-(2 * (π:ℂ) * Complex.I * ((a:ℂ)*x + (b:ℂ)*y) / ((c*q:ℕ):ℂ)))

def phase (ν v c q : ℕ) (a b : ℤ) (M N w z t : ℝ) :=
  w*(4*π*√(v*M*N)/c * sin t - freq a M c q * exp z - freq b N c q * exp (-z)) - ν*t

theorem phase_split (ν v c q : ℕ) (a b : ℤ) (M N w z t : ℝ) :
    wave (phase ν v c q a b M N w z t) =
      character c q a b (X M w z) (Y N w z) *
        angular ν (w*(4*π*√(v*M*N)/c)) t := by
  unfold wave character angular
  rw [wave,← Complex.exp_add]
  congr 1
  unfold phase X Y freq
  push_cast
  ring

def amp (J L : Instance) (u : ℕ) (W : ℝ × ℝ → ℂ) (M N w z : ℝ) :=
  W (X M w z,Y N w z) *
    ((Vr J (u*X M w z)*Vr L (Y N w z):ℝ):ℂ)

def original (J L : Instance) (u v c q : ℕ) (W : ℝ × ℝ → ℂ) (a b : ℤ)
    (p : ℝ × ℝ) :=
  W p * F J L u v c p * character c q a b p.1 p.2


theorem pointwise (J L : Instance) (u : ℕ) {v : ℕ} (hv : 0 < v) (c q : ℕ)
    (W : ℝ × ℝ → ℂ) (a b : ℤ) {M N w : ℝ} (hm : 0 < M) (hn : 0 < N)
    (hw : 0 < w) (z : ℝ) :
    jac M N w • original J L u v c q W a b (X M w z,Y N w z) =
      ((√(M*N)/π:ℝ):ℂ) * amp J L u W M N w z *
        ∫ t in -π..π, wave (phase (order J) v c q a b M N w z t) := by
  have hx : 0 < X M w z := by unfold X; positivity
  have hy : 0 < Y N w z := by unfold Y; positivity
  have he := bessel_scale hm hn hw (Nat.cast_pos.mpr hv) z c
  simp_rw [phase_split]
  rw [intervalIntegral.integral_const_mul,full_angle,← he]
  unfold original F amp
  dsimp only
  rw [if_pos ⟨hx,hy⟩,Complex.real_smul]
  have hj : (jac M N w:ℂ) = (2:ℂ)*√(M*N)*√(X M w z * Y N w z) := by
    exact_mod_cast (div_eq_iff (by positivity)).mp (jac_scale hm hn hw z)
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hr : (√(X M w z * Y N w z):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr₁ : (√(X M w z):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr₂ : (√(Y N w z):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hj]
  push_cast
  field_simp
  ring

theorem transform_angular (J L : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (c q : ℕ) (W : ℝ × ℝ → ℂ) (hw : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (hs : tsupport W ⊆ {p | 0 < p.1 ∧ 0 < p.2})
    (a b : ℤ) {M N : ℝ} (hm : 0 < M) (hn : 0 < N) :
    DoublePoisson.transform (c*q) (fun p => W p * F J L u v c p) (a,b) =
      ((√(M*N)/π:ℝ):ℂ) * ∫ z : ℝ, ∫ w in Ioi (0:ℝ),
        amp J L u W M N w z * ∫ t in -π..π, wave (phase (order J) v c q a b M N w z t) := by
  obtain ⟨hs',hc',_⟩ := Kernel.smooth_cut J L hu hv c W hw hc hs
  let g := original J L u v c q W a b
  have hg : Continuous g := by
    have ht : Continuous (fun p : ℝ × ℝ => character c q a b p.1 p.2) := by
      unfold character
      fun_prop
    exact hs'.continuous.mul ht
  have hc'' : HasCompactSupport g := hc'.mul_right
  have he : DoublePoisson.transform (c*q) (fun p => W p * F J L u v c p) (a,b) =
      ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), g (x,y) := by
    have he (x : ℝ) : (∫ y, g (x,y)) =
        (Ioi (0:ℝ)).indicator (fun x => ∫ y in Ioi (0:ℝ), g (x,y)) x := by
      by_cases h : 0 < x
      · have hf : (fun y => g (x,y)) = (Ioi (0:ℝ)).indicator (fun y => g (x,y)) := by
          funext y
          by_cases hy : 0 < y <;> simp [g,original,F,h,hy,Set.indicator]
        rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
        exact (congrArg (fun f : ℝ → ℂ => ∫ y, f y) hf).trans (integral_indicator measurableSet_Ioi)
      · simp [g,original,F,h,Set.indicator]
    change (∫ x : ℝ, ∫ y, g (x,y)) = _
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioi]
  rw [he,radial hm hn g hg.measurable (hg.integrable_of_hasCompactSupport hc''),
    ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w h => ?_
  dsimp only
  rw [← mul_assoc ((√(M*N)/π:ℝ):ℂ)]
  exact pointwise J L u hv c q W a b hm hn h z

end QuadraticTwists.Arithmetic.Angular
