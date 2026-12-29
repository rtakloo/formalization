import HilbertTTRealAbsolute
import HilbertTTAbsoluteBox
import HilbertTTRegularBoxCost
import Mathlib.Data.Nat.Choose.Central

/-! §26, v1 lines 5814–5828 and 5839–5841. Uniform absolute real orbital bound.
We use the logarithmic chart of the manuscript and replace the polar
integration by two scaled Cauchy integrals. Here h=k/2 and the factor
four accounts for both signs of x and the logarithmic Jacobian.
The exact central binomial expression for the calibrated diagonal
gives its required lower bound by induction in place of Stirling. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real Set
open scoped ENNReal
set_option maxHeartbeats 1400000

def ttAbsProfileReal (h : ℕ) (A B C a b : ℝ) :=
  ((↑(2*h-1:ℕ):ℝ)/(4*π)) / (C + A*sinh a^2 + B*sinh b^2)^h

def ttAbsCauchy (x : ℝ) := (1 + x^2)⁻¹

def ttAbsConstant := 6 / π * (∫ x, ttAbsCauchy x)^2

theorem tt_abs_component {A C : ℝ} (ha : 0 < A) (hc : 0 < C)
    (n : ℕ) (x : ℝ) :
    1 + (√(n*A/C)*x)^2 ≤ (1 + A*sinh x^2/C)^n := by
  have hs : x^2 ≤ sinh x^2 := by
    rcases le_total 0 x with hx|hx
    · exact pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) _
    have hh := pow_le_pow_left₀ (neg_nonneg.mpr hx)
      (self_le_sinh_iff.mpr (neg_nonneg.mpr hx)) 2
    simpa using hh
  rw [mul_pow,sq_sqrt (by positivity)]
  have hp : 0 ≤ A*sinh x^2/C := by positivity
  apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ A*sinh x^2/C) n)
  rw [show n*A/C*x^2 = n*(A*x^2/C) by ring]
  gcongr

theorem tt_abs_separate {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 1 ≤ C)
    {h : ℕ} (a b : ℝ) :
    ttAbsProfileReal h A B C a b ≤
      (↑(2*h-1:ℕ):ℝ)/(4*π)/C^h *
      (ttAbsCauchy (√(↑(h/2:ℕ)*A/C)*a) * ttAbsCauchy (√(↑(h/2:ℕ)*B/C)*b)) := by
  have hc' : 0 < C := by linarith
  have hu : 0 ≤ A*sinh a^2/C := by positivity
  have hv : 0 ≤ B*sinh b^2/C := by positivity
  let n := h/2
  let z := 1 + A*sinh a^2/C + B*sinh b^2/C
  have hz : 1 ≤ z := by unfold z; linarith
  have h1 := (tt_abs_component ha hc' n a).trans
    (pow_le_pow_left₀ (by positivity) (show 1+A*sinh a^2/C ≤ z by unfold z; linarith) n)
  have h2 := (tt_abs_component hb hc' n b).trans
    (pow_le_pow_left₀ (by positivity) (show 1+B*sinh b^2/C ≤ z by unfold z; linarith) n)
  have h3 := mul_le_mul h1 h2 (by positivity) (pow_nonneg (by linarith) _)
  rw [← pow_add] at h3
  have h4 := h3.trans (pow_le_pow_right₀ hz (show n+n ≤ h by unfold n; omega))
  have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hc'.le h)
  rw [← mul_pow,show C*z = C+A*sinh a^2+B*sinh b^2 by unfold z; field_simp] at h5
  unfold ttAbsProfileReal ttAbsCauchy
  rw [← mul_inv,← div_eq_mul_inv,div_div _ (C^h)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact h5

theorem tt_abs_chart {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 1 ≤ C)
    {h : ℕ} (hh : 2 ≤ h) :
    Integrable (fun p : ℝ × ℝ => ttAbsProfileReal h A B C p.1 p.2) (volume.prod volume) ∧
    4 * (∫ p : ℝ × ℝ, ttAbsProfileReal h A B C p.1 p.2 ∂volume.prod volume) ≤
      ttAbsConstant * C / C^h / √(A*B) := by
  let n : ℝ := ↑(h/2:ℕ)
  have hn : 0 < n := by unfold n; exact_mod_cast (show 0 < h/2 by omega)
  have hc' : 0 < C := by linarith
  let r := √(n*A/C)
  let s := √(n*B/C)
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hI : Integrable ttAbsCauchy := integrable_inv_one_add_sq
  have hJ := (((integrable_comp_mul_left_iff ttAbsCauchy hr.ne').2 hI).mul_prod
    ((integrable_comp_mul_left_iff ttAbsCauchy hs.ne').2 hI)).const_mul
      ((↑(2*h-1:ℕ):ℝ)/(4*π)/C^h)
  have hP : Integrable (fun p : ℝ × ℝ => ttAbsProfileReal h A B C p.1 p.2) (volume.prod volume) := by
    apply hJ.mono'
    · unfold ttAbsProfileReal
      apply Measurable.aestronglyMeasurable
      fun_prop
    filter_upwards with p
    rw [Real.norm_of_nonneg (show 0 ≤ ttAbsProfileReal h A B C p.1 p.2 by
      unfold ttAbsProfileReal; positivity)]
    exact tt_abs_separate ha hb hc _ _
  refine ⟨hP,?_⟩
  have hm := integral_mono hP hJ (fun p => tt_abs_separate ha hb hc p.1 p.2)
  apply le_trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4))
  rw [integral_const_mul,integral_prod_mul (fun x => ttAbsCauchy (r*x)) (fun y => ttAbsCauchy (s*y)),
    Measure.integral_comp_mul_left,Measure.integral_comp_mul_left,smul_eq_mul,smul_eq_mul,
    abs_of_pos (inv_pos.mpr hr),abs_of_pos (inv_pos.mpr hs)]
  have hrs : r*s = n/C*√(A*B) := by
    unfold r s
    rw [← sqrt_mul (by positivity),show n*A/C*(n*B/C) = (n/C)^2*(A*B) by ring,
      sqrt_mul (by positivity),sqrt_sq (by positivity)]
  have hnum : (↑(2*h-1:ℕ):ℝ) ≤ 6*n := by unfold n; exact_mod_cast (show 2*h-1 ≤ 6*(h/2) by omega)
  rw [show r⁻¹ * (∫ x, ttAbsCauchy x) * (s⁻¹ * (∫ x, ttAbsCauchy x)) =
    (r*s)⁻¹ * (∫ x, ttAbsCauchy x)^2 by rw [mul_inv]; ring,hrs]
  unfold ttAbsConstant
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity))
      (pow_nonneg hc'.le h)) (by positivity)) (by norm_num : (0:ℝ) ≤ 4))
  exact le_of_eq (by field_simp; ring)


def ttAbsBefore (h : ℕ) (t x y : ℝ) :=
  ‖realProjector (2*h-1) !![y,t/x;x*y,1]‖

theorem tt_abs_before_formula {h : ℕ} (hh : 2 ≤ h) (t x y : ℝ) (hx : x ≠ 0) :
    ttAbsBefore h t x y =
    if 0 < y*(1-t) then
      (↑(2*h-1:ℕ):ℝ)/(4*π) / (((y+1)^2+(x*y-t/x)^2)/(4*(y*(1-t))))^h
    else 0 := by
  have hdet : (!![y,t/x;x*y,1] : Matrix (Fin 2) (Fin 2) ℝ).det = y*(1-t) := by
    simp only [Matrix.det_fin_two_of]
    field_simp
    ring
  rw [ttAbsBefore,realProjector,hdet]
  split_ifs with hd
  · rw [show 2*h-1+1 = 2*h by omega]
    change ‖(↑(2*h-1:ℕ):ℂ)/(4*↑π) * (2*Complex.I)^(2*h) *
      (↑(√(y*(1-t))):ℂ)^(2*h) /
      (-(↑(t/x):ℂ) + ↑(x*y) + Complex.I * (↑y + ↑(1:ℝ)))^(2*h)‖ = _
    have he : ‖-(↑(t/x):ℂ) + ↑(x*y) + Complex.I * (↑y + ↑(1:ℝ))‖^2 =
        (y+1)^2+(x*y-t/x)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp
      ring
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pi_pos,abs_of_pos (sqrt_pos.mpr hd),
      Complex.norm_I,mul_one,pow_mul _ 2 h,he,sq_sqrt hd.le]
    rw [show ‖(4:ℂ)‖ = 4 by norm_num,show ‖(2:ℂ)‖ = 2 by norm_num]
    norm_num
    simp only [div_pow,div_div_eq_mul_div,mul_pow]
    ring
  exact norm_zero

theorem tt_abs_height_real (u : ℝ) :
    max 1 (max |u| |1+u|) = (1 + |1+u| + |u|)/2 := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (by linarith : 0 ≤ 1+u),
      max_eq_right (by linarith : u ≤ 1+u),max_eq_right (by linarith : 1 ≤ 1+u)]
    ring
  rw [abs_of_nonpos h]
  rcases le_total 0 (1+u) with hu|hu
  · rw [abs_of_nonneg hu,max_eq_left (max_le (by linarith) (by linarith))]
    ring
  rw [abs_of_nonpos hu,max_eq_left (by linarith : -(1+u) ≤ -u),
    max_eq_right (by linarith : 1 ≤ -u)]
  ring

theorem tt_abs_exp (a : ℝ) :
    exp a ^ 2 + (exp a ^ 2)⁻¹ = 2 + 4*sinh a^2 := by
  rw [sinh_eq,exp_neg]
  field_simp
  ring

theorem tt_abs_log_profile {h : ℕ} (hh : 2 ≤ h) {t : ℝ} (ht : t ≠ 1) (ht0 : t ≠ 0)
    (a b : ℝ) :
    let u := t/(1-t)
    ttAbsBefore h t (√|t| / exp a * exp b) ((1-t)/|1-t| * exp (2*a)) =
      ttAbsProfileReal h |1+u| |u| (max 1 (max |u| |1+u|)) a b := by
  intro u
  let y := (1-t)/|1-t| * exp (2*a)
  let x := √|t| / exp a * exp b
  have hp : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hx : 0 < x := by unfold x; positivity
  have hd : y*(1-t) = |1-t| * exp a ^2 := by
    unfold y
    rw [mul_right_comm,tt_sign_identity ht,show exp (2*a) = exp a ^2 by rw [two_mul,exp_add,sq]]
  have hy : y^2 = (exp a ^2)^2 := by
    unfold y
    rw [mul_pow,div_pow,sq_abs,div_self (pow_ne_zero 2 (sub_ne_zero.mpr ht.symm)),
      one_mul,show exp (2*a) = exp a ^2 by rw [two_mul,exp_add,sq]]
  have hx2 : x^2 = |t| / exp a ^2 * exp b ^2 := by
    unfold x
    rw [mul_pow,div_pow,sq_sqrt (abs_nonneg _)]
  have he : (y+1)^2+(x*y-t/x)^2 =
      y^2+1+2*(y*(1-t))+x^2*y^2+t^2/x^2 := by
    field_simp
    ring
  have hu : |1+u| = 1 / |1-t| := by
    rw [show 1+u = 1/(1-t) by unfold u; field_simp [sub_ne_zero.mpr ht.symm],
      abs_div,abs_one]
  have hv : |u| = |t| / |1-t| := abs_div _ _
  change ttAbsBefore h t x y = _
  rw [tt_abs_before_formula hh t x y hx.ne', if_pos (by rw [hd]; positivity),
    ttAbsProfileReal,tt_abs_height_real,hu,hv,he,hy,hd,hx2,← sq_abs t]
  have hxa := tt_abs_exp a
  have hxb := tt_abs_exp b
  have hxa' : sinh a^2 = (exp a ^2 + (exp a ^2)⁻¹ - 2)/4 := by linarith
  have hxb' : sinh b^2 = (exp b ^2 + (exp b ^2)⁻¹ - 2)/4 := by linarith
  rw [hxa',hxb']
  congr 2
  field_simp
  rw [← sq_abs t]
  ring

variable (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include hρ

theorem tt_abs_even_chart (g : ℝ → ℝ) (hs : ∀ x, g (-x) = g x) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝˣ, g x.val ∂ρ) = 2 * ∫ b, g (r*exp b) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,tt_real_density ρ hρ (fun y => ↑(g y))]
  have hzero : (↑(g 0):ℂ) / ↑|(0:ℝ)| = 0 := by simp
  have he (x : ℝ) : (↑(g (-x)):ℂ)/↑|-x| = starRingEnd ℂ ((↑(g x):ℂ)/↑|x|) := by
    simp [hs]
  rw [tt_real_split (fun x => (↑(g x):ℂ)/↑|x|) hzero he,tt_real_log_change (fun y => ↑(g y)) hr,
    integral_complex_ofReal]
  simp
  ring

theorem tt_abs_positive_chart (g : ℝ → ℝ) (hs : ∀ x ≤ 0, g x = 0) :
    (∫ x : ℝˣ, g x.val ∂ρ) = 2 * ∫ a : ℝ, g (exp (2*a)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,tt_real_density ρ hρ (fun y => ↑(g y))]
  have he : (fun x : ℝ => (↑(g x):ℂ)/↑|x|) =
      (Ioi 0).indicator (fun x : ℝ => (↑(g x):ℂ)/↑|x|) := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx)]
    rw [indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from hx),hs x (le_of_not_gt hx)]
    simp
  rw [he,integral_indicator measurableSet_Ioi,tt_real_log_change (fun y => ↑(g y)) zero_lt_one]
  simp only [one_mul,integral_complex_ofReal]
  rw [Measure.integral_comp_mul_left (fun a => g (exp a)) 2,smul_eq_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  norm_num
  ring

theorem tt_abs_real_integral {h : ℕ} (hh : 2 ≤ h) {t : ℝ} (ht : t ≠ 1) (ht0 : t ≠ 0) :
    let u := t/(1-t)
    let C := max 1 (max |u| |1+u|)
    (∫ p : ℝˣ × ℝˣ, ‖realProjector (2*h-1) (ttRegularMatrix t p)‖ ∂ρ.prod ρ) ≤
      ttAbsConstant / C / √|u*(1+u)| := by
  intro u C
  have hne := sub_ne_zero.mpr ht.symm
  have ha : 0 < |1+u| := by
    rw [show 1+u = 1/(1-t) by unfold u; field_simp [sub_ne_zero.mpr ht.symm]]
    positivity
  have hb : 0 < |u| := by unfold u; positivity
  have hc : 1 ≤ C := le_max_left _ _
  obtain ⟨hi,hbnd⟩ := tt_abs_chart ha hb hc hh
  have hσ : (1-t)/|1-t| ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ht.symm) (abs_ne_zero.mpr (sub_ne_zero.mpr ht.symm))
  let σ := Units.mk0 _ hσ
  letI : SigmaFinite ρ := by
    rw [mixed_real_unit_window_unique ρ hρ]
    exact mixed_real_units_sigma_finite
  let g := fun p : ℝˣ × ℝˣ => ‖realProjector (2*h-1) (ttRegularMatrix t p)‖
  let j := fun y : ℝ => ∫ x : ℝˣ, ttAbsBefore h t x.val (σ.val*y) ∂ρ
  have hvan (y : ℝ) (hy : y ≤ 0) : j y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [tt_abs_before_formula hh _ _ _ x.ne_zero,if_neg]
    · rfl
    rw [mul_right_comm,show σ.val*(1-t) = |1-t| from tt_sign_identity ht]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hy)
  have hval (a : ℝ) : j (exp (2*a)) =
      2 * ∫ b, ttAbsProfileReal h |1+u| |u| C a b := by
    have he (x : ℝ) :
        ttAbsBefore h t (-x) (σ.val * exp (2*a)) = ttAbsBefore h t x (σ.val * exp (2*a)) := by
      by_cases hx : x = 0
      · simp [hx]
      rw [tt_abs_before_formula hh _ _ _ (neg_ne_zero.mpr hx),tt_abs_before_formula hh _ _ _ hx,
        neg_mul,div_neg_eq_neg_div,neg_sub_neg,← neg_sub (x*(σ.val * exp (2*a))),neg_sq]
    unfold j
    rw [tt_abs_even_chart ρ hρ (fun x => ttAbsBefore h t x (σ.val * exp (2*a))) he (by positivity : 0 < √|t| / exp a)]
    congr 1
    apply integral_congr_ae
    filter_upwards with b
    exact tt_abs_log_profile hh ht ht0 a b
  have hpre : (∫ p, g p ∂ρ.prod ρ) = ∫ x : ℝˣ, j x.val ∂ρ := by
    have hg : Integrable g (ρ.prod ρ) := (tt_real_absolute ρ hρ ht0 hh).norm
    letI : BorelSpace ℝˣ := by
      constructor
      change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ) = borel ℝˣ
      rw [BorelSpace.measurable_eq (α := ℝ), ← borel_comap,
        ← (Units.isEmbedding_val₀ (G₀ := ℝ)).isInducing.eq_induced]
    letI : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
    have hm := ttChange_preserving ρ
    rw [← hm.integral_comp' g]
    change (∫ p, (g ∘ ttChange ℝˣ) p ∂ρ.prod ρ) = _
    rw [integral_prod_symm (g ∘ ttChange ℝˣ)
      ((hm.integrable_comp_emb (ttChange ℝˣ).measurableEmbedding).2 hg)]
    simp only [Function.comp_apply]
    rw [
      ← integral_mul_left_eq_self (μ := ρ)
        (fun y : ℝˣ => ∫ x : ℝˣ, g (ttChange ℝˣ (x,y)) ∂ρ) σ]
    apply integral_congr_ae
    filter_upwards with y
    unfold j
    apply integral_congr_ae
    filter_upwards with x
    unfold g
    rw [ttRegularMatrix_change]
    simp [ttBefore,ttAbsBefore,div_eq_mul_inv]
  apply le_trans hpre.le
  rw [tt_abs_positive_chart ρ hρ _ hvan]
  simp_rw [hval]
  rw [integral_const_mul,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num,← integral_prod _ hi]
  apply le_trans hbnd
  rw [abs_mul,mul_comm |u|]
  have hnon : 0 ≤ ttAbsConstant := by unfold ttAbsConstant; positivity
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ttAbsConstant * C / C^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ hc hh
    _ = _ := by field_simp; ring

omit hρ in
theorem tt_abs_central (n : ℕ) :
    √((n:ℝ)+1) * (n.centralBinom:ℝ) ≤ 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) = 2*(2*(n:ℝ)+1)*n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hs : √((n:ℝ)+1+1)*(2*(2*(n:ℝ)+1)) ≤ ((n:ℝ)+1)*4*√((n:ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow _ (√((n:ℝ)+1)),sq_sqrt (by positivity),sq_sqrt (by positivity)]
      nlinarith [show 0 ≤ (n:ℝ) by positivity]
    rw [Nat.cast_succ,pow_succ]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
    rw [mul_left_comm,he,← mul_assoc]
    calc
      _ ≤ ((n:ℝ)+1)*4*√((n:ℝ)+1)*n.centralBinom :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = ((n:ℝ)+1)*4*(√((n:ℝ)+1)*n.centralBinom) := by ring
      _ ≤ ((n:ℝ)+1)*4*4^n := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

omit hρ in
theorem tt_abs_mass_identity (n : ℕ) :
    ttRealMass (n+1) * (π:ℂ) * n.centralBinom = 4^n := by
  have hp : 0 < (↑(n+1:ℕ):ℂ).re := by simp; positivity
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral hp hp
  rw [← Nat.cast_add,show n+1+(n+1) = 2*n+1+1 by omega,Nat.cast_succ,
    Complex.Gamma_nat_eq_factorial,Nat.cast_succ,Complex.Gamma_nat_eq_factorial] at hb
  have hf : ((2*n+1).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb' := (eq_div_iff hf).mpr (by rw [hb,mul_comm] :
    Complex.betaIntegral ((n:ℂ)+1) ((n:ℂ)+1) * ((2*n+1).factorial:ℂ) =
      (n.factorial:ℂ)*n.factorial)
  have hc : n.centralBinom*n.factorial*n.factorial = (2*n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa [show 2*n-n=n by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hn : ((2*n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf' : ((2*n).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [ttRealMass,show 2*(n+1)-1 = 2*n+1 by omega,Nat.cast_succ n,hb',
    pow_mul (2:ℂ),show (2:ℂ)^2 = 4 by norm_num,pow_succ,Nat.factorial_succ (2*n),Nat.cast_mul (2*n+1) (2*n).factorial]
  rw [div_mul_eq_mul_div,div_mul_div_comm,div_mul_eq_mul_div,div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hπ) (mul_ne_zero hn hf'))]
  have he : (n.centralBinom:ℂ)*n.factorial*n.factorial = (↑(2*n).factorial:ℂ) := by exact_mod_cast hc
  rw [← he]
  ring

theorem tt_abs_mass_lower {h : ℕ} (hh : 2 ≤ h) :
    √(2*(h:ℝ)) ≤ (√2*π) *
      ‖∫ y : ℝˣ, realProjector (2*h-1) !![y.val,0;0,1] ∂ρ‖ := by
  rw [(tt_real_diagonal ρ hρ hh).2]
  obtain _|n := h
  · omega
  have h := congrArg norm (tt_abs_mass_identity n)
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,norm_eq_abs,abs_of_pos pi_pos,
    norm_pow,show ‖(4:ℂ)‖ = 4 by norm_num] at h
  have hp : 0 < (n.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  rw [sqrt_mul (by norm_num),Nat.cast_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm π,h]
  exact tt_abs_central n


open NumberField Oscillation Finset
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)

def ttAbsRealProduct (μ : Measure ℝˣ) (h : V → ℕ) (t : F) :=
  ∏ v, (∫ p : ℝˣ × ℝˣ, ‖realProjector (2*h v-1) (ttRegularMatrix (a₀ t v) p)‖ ∂μ.prod μ) /
    ‖∫ y : ℝˣ, realProjector (2*h v-1) !![y.val,0;0,1] ∂μ‖

theorem tt_abs_real_product (h : V → ℕ) (hh : ∀ v, 2 ≤ h v)
    (t : F) (ht : t ≠ 1) (ht0 : t ≠ 0) :
    let u := t/(1-t)
    let H := ∏ v, ttAbsHeight u v
    let P := ∏ v, |a₀ (u*(1+u)) v|
    let K := ∏ v, 2*(h v:ℝ)
    ttAbsRealProduct ρ h t ≤
      (ttAbsConstant * (√2*π))^d / √K * H⁻¹ * (1/√P) := by
  intro u H P K
  have ha : 0 ≤ ttAbsConstant := by unfold ttAbsConstant; positivity
  let B := ttAbsConstant * (√2*π)
  have he : ttAbsRealProduct ρ h t ≤
      ∏ v, B / √(2*(h v:ℝ)) / ttAbsHeight u v / √|a₀ (u*(1+u)) v| := by
    apply prod_le_prod
    · intro v _
      exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _)
    intro v _
    let E := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)
    have ht' : E t ≠ 1 := fun e => ht (E.injective (e.trans (map_one _).symm))
    have hz : E t ≠ 0 := (map_ne_zero E).mpr ht0
    have h1 := tt_abs_real_integral ρ hρ (hh v) ht' hz
    have h2 := tt_abs_mass_lower ρ hρ (hh v)
    let M := ‖∫ y : ℝˣ, realProjector (2*h v-1) !![y.val,0;0,1] ∂ρ‖
    have hp : 0 < (h v:ℝ) := by exact_mod_cast (show 0 < h v from by have := hh v; omega)
    have h3 : 1/M ≤ (√2*π)/√(2*(h v:ℝ)) := by
      have hm : 0 < M := norm_pos_iff.mpr
        (((tt_real_diagonal ρ hρ (hh v)).2).trans_ne (tt_real_mass_ne (hh v)))
      rw [div_le_div_iff₀ hm (by positivity),one_mul]
      exact h2
    have h4 := mul_le_mul h1 h3 (by positivity) (by positivity)
    simp only [one_div,← div_eq_mul_inv] at h4
    have heu : E u = E t/(1-E t) := by rw [show u = t/(1-t) by rfl,map_div₀,map_sub,map_one]
    unfold ttAbsHeight B arch
    change _ ≤ ttAbsConstant * (√2*π) / √(2*(h v:ℝ)) /
      max 1 (max |E u| |E (1+u)|) / √|E (u*(1+u))|
    rw [map_mul,map_add,map_one,heu]
    apply le_trans h4
    exact le_of_eq (by simp only [div_eq_mul_inv]; ring)
  apply le_trans he
  simp only [prod_div_distrib,prod_const,card_univ,Real.sqrt_eq_rpow]
  rw [Real.finset_prod_rpow _ (fun v => 2*(h v:ℝ)) (fun _ _ => by positivity),
    Real.finset_prod_rpow _ (fun v => |a₀ (u*(1+u)) v|) (fun _ _ => abs_nonneg _)]
  unfold H P K B
  simp only [Real.sqrt_eq_rpow,div_eq_mul_inv,one_mul,le_refl]

omit hρ [ρ.IsHaarMeasure] in
theorem tt_abs_real_compare (h : V → ℕ) (t : F) :
    ‖ttRegularReal ρ h t‖ ≤ ttAbsRealProduct ρ h t := by
  rw [ttRegularReal,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro v _
  rw [norm_div]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)

end QuadraticTwists.Hilbert.Hecke
