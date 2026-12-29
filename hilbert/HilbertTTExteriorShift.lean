import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §27, v1 lines 6081–6094. Shift the exterior orbital down
by iπ/2. A uniform majorant controls both horizontal integrals
and both discarded vertical edges. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real Set Filter
open scoped Topology Interval
set_option maxHeartbeats 1200000

def ttExtDen (θ A : ℝ) (z : ℂ) :=
  (cosh θ : ℂ) + Complex.I * A * Complex.sinh z

def ttExt (θ A : ℝ) (h : ℕ) (z : ℂ) := ((ttExtDen θ A z)^h)⁻¹

def ttExtLine (θ A : ℝ) (h : ℕ) (y x : ℝ) := ttExt θ A h (x + y * Complex.I)

theorem tt_ext_cosh (x : ℝ) : (1+x^2)/2 ≤ cosh x := by
  have hs : (x/2)^2 ≤ sinh (x/2)^2 := by
    rcases le_total 0 (x/2) with hx|hx
    · exact pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) _
    have hh := pow_le_pow_left₀ (neg_nonneg.mpr hx)
      (self_le_sinh_iff.mpr (neg_nonneg.mpr hx)) 2
    simpa using hh
  have he := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))] at he
  nlinarith [cosh_sq_sub_sinh_sq (x/2)]

variable {θ A : ℝ} {h : ℕ}
theorem tt_ext_lower (ha : 0 < A) (he : A = sinh θ) (x y : ℝ)
    (hy : y ∈ Icc (-(π/2)) 0) :
    1 ≤ ‖ttExtDen θ A (x + y * Complex.I)‖ ∧
    A * cosh x ≤ ‖ttExtDen θ A (x + y * Complex.I)‖ := by
  have hs := sin_nonpos_of_nonnpos_of_neg_pi_le hy.2 (by linarith [hy.1,pi_pos])
  have hR : (ttExtDen θ A (x + y * Complex.I)).re = cosh θ - A * cosh x * sin y := by
    rw [ttExtDen,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,← Complex.ofReal_cosh,← Complex.ofReal_sinh,← Complex.ofReal_sin,← Complex.ofReal_cos]
    simp [Complex.sin_ofReal_re]
    ring
  have hI : (ttExtDen θ A (x + y * Complex.I)).im = A * sinh x * cos y := by
    rw [ttExtDen,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,← Complex.ofReal_cosh,← Complex.ofReal_sinh,← Complex.ofReal_sin,← Complex.ofReal_cos]
    simp [Complex.sinh_ofReal_re,Complex.cos_ofReal_re]
    ring
  have hn := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (cosh_pos x).le) hs
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [hR]
    linarith [one_le_cosh θ]
  apply (sq_le_sq₀ (mul_nonneg ha.le (cosh_pos _).le) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,hR,hI]
  have hθ := cosh_sq_sub_sinh_sq θ
  rw [← he] at hθ
  nlinarith only [hθ,mul_nonpos_of_nonneg_of_nonpos (cosh_pos θ).le hn,
    congrArg (fun z => A^2 * (sinh x)^2 * z) (sin_sq_add_cos_sq y),
    congrArg (fun z => A^2 * (sin y)^2 * z) (cosh_sq_sub_sinh_sq x),
    congrArg (fun z => A^2 * z) (cosh_sq_sub_sinh_sq x),sq_nonneg (A * sin y)]

theorem tt_ext_major (ha : 0 < A) (he : A = sinh θ) (hh : 1 ≤ h) (x y : ℝ)
    (hy : y ∈ Icc (-(π/2)) 0) :
    ‖ttExtLine θ A h y x‖ ≤ (2/A) * (1+x^2)⁻¹ := by
  obtain ⟨h1,h2⟩ := tt_ext_lower ha he x y hy
  rw [ttExtLine,ttExt,norm_inv,norm_pow,← div_eq_mul_inv,div_div]
  have hb := (mul_le_mul_of_nonneg_left (tt_ext_cosh x) ha.le).trans
    (h2.trans (le_self_pow₀ h1 (by omega : h ≠ 0)))
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem tt_ext_ne (ha : 0 < A) (he : A = sinh θ) (z : ℂ)
    (hz : z.im ∈ Icc (-(π/2)) 0) : ttExtDen θ A z ≠ 0 := by
  have hn := (tt_ext_lower ha he z.re z.im hz).1
  rw [Complex.re_add_im] at hn
  exact norm_pos_iff.mp (zero_lt_one.trans_le hn)

theorem tt_ext_integrable (ha : 0 < A) (he : A = sinh θ) (hh : 1 ≤ h) {y : ℝ}
    (hy : y ∈ Icc (-(π/2)) 0) : Integrable (ttExtLine θ A h y) := by
  have hc : Continuous (ttExtLine θ A h y) := by
    unfold ttExtLine ttExt
    apply Continuous.inv₀
    · unfold ttExtDen
      fun_prop
    intro x
    exact pow_ne_zero _ (tt_ext_ne ha he _ (by simpa using hy))
  exact (integrable_inv_one_add_sq.const_mul (2/A)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => tt_ext_major ha he hh x y hy)

def ttExtEdge (θ A : ℝ) (h : ℕ) (x : ℝ) :=
  ∫ y in (0:ℝ)..-(π/2), ttExtLine θ A h y x

theorem tt_ext_edge (ha : 0 < A) (he : A = sinh θ) (hh : 1 ≤ h)
    {g : ℝ → ℝ} (hg : ∀ x, (g x)^2 = x^2) :
    Tendsto (fun x => ttExtEdge θ A h (g x)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => 1 + x^2) atTop atTop :=
    tendsto_atTop_mono (fun x => by linarith : ∀ x : ℝ, x^2 ≤ 1+x^2)
      (tendsto_pow_atTop (by decide))
  have hl := ((ht.inv_tendsto_atTop.const_mul (2/A)).mul_const |-(π/2) - 0|)
  rw [mul_zero,zero_mul] at hl
  refine squeeze_zero_norm (fun x => ?_) hl
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_ge (by linarith [pi_pos])] at hy
  simpa only [hg] using tt_ext_major ha he hh (g x) y ⟨hy.1.le,hy.2⟩

theorem tt_ext_rectangle (ha : 0 < A) (he : A = sinh θ) (h : ℕ) (r : ℝ) :
    (∫ x in -r..r, ttExtLine θ A h 0 x) - (∫ x in -r..r, ttExtLine θ A h (-(π/2)) x)
      + Complex.I • ttExtEdge θ A h r - Complex.I • ttExtEdge θ A h (-r) = 0 := by
  let z := ((-r:ℝ) : ℂ)
  let w := (r:ℂ) + ((-(π/2):ℝ) : ℂ)*Complex.I
  have hd : DifferentiableOn ℂ (ttExt θ A h) ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) := by
    intro u hu
    have hy : u.im ∈ Icc (-(π/2)) 0 := by
      have hy : u.im ∈ [[z.im,w.im]] := hu.2
      simpa [z,w,uIcc_of_ge (show -(π/2) ≤ 0 by linarith [pi_pos])] using hy
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.inv
    · unfold ttExtDen
      fun_prop
    exact pow_ne_zero _ (tt_ext_ne ha he u hy)
  simpa [z,w,ttExtEdge,ttExtLine] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z w hd

theorem tt_ext_bottom (θ A : ℝ) (h : ℕ) (x : ℝ) :
    ttExtLine θ A h (-(π/2)) x = (↑(((cosh θ + A*cosh x)^h)⁻¹) : ℂ) := by
  rw [ttExtLine,ttExt,ttExtDen,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,
    ← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_neg,Real.cos_neg,Real.sin_pi_div_two,
    Real.cos_pi_div_two,← Complex.ofReal_cosh]
  push_cast
  simp only [mul_zero,zero_add]
  have hi := Complex.I_sq
  congr 2
  linear_combination -(A:ℂ) * Complex.cosh x * hi

theorem tt_ext_shift (ha : 0 < A) (he : A = sinh θ) (hh : 1 ≤ h) :
    (∫ x : ℝ, (((cosh θ : ℂ) + Complex.I * A * (sinh x:ℂ))^h)⁻¹) =
      (↑(∫ x : ℝ, ((cosh θ + A*cosh x)^h)⁻¹) : ℂ) := by
  have ht (y : ℝ) (hy : y ∈ Icc (-(π/2)) 0) :=
    intervalIntegral_tendsto_integral (tt_ext_integrable ha he hh hy)
      tendsto_neg_atTop_atBot (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)
  have hl := tt_ext_edge ha he hh (g:=fun x => -x) (fun x => neg_sq x)
  have hr := tt_ext_edge ha he hh (g:=fun x => x) (fun x => rfl)
  have hm : -(π/2) ≤ 0 := by linarith [pi_pos]
  have hu := (((ht 0 ⟨hm,le_rfl⟩).sub (ht _ ⟨le_rfl,hm⟩)).add
    (hr.const_smul Complex.I)).sub (hl.const_smul Complex.I)
  have hz := tendsto_nhds_unique hu (tendsto_const_nhds (x:= (0:ℂ)) |>.congr
    (fun r => (tt_ext_rectangle ha he h r).symm))
  simp only [smul_zero,sub_zero,add_zero,sub_eq_zero,tt_ext_bottom] at hz
  rw [integral_complex_ofReal] at hz
  simpa [ttExtLine,ttExt,ttExtDen] using hz

end QuadraticTwists.Hilbert.Hecke
