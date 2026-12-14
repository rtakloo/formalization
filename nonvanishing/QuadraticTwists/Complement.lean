import QuadraticTwists.MellinBounds
import QuadraticTwists.Petersson
import QuadraticTwists.Poisson
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complementary Bessel integral at the zero frequency, §5

The Mellin transform of J_ν is the classical input DLMF (10.22.43),
restricted to the range of absolute convergence used here. The contour
shift uses the general Gaussian residue rule in MellinBounds.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Complement

open Real Filter MeasureTheory Set Functional MellinBounds
open Petersson (bessel bessel_diff order order_eq)

/-- The standard Mellin integral at absolutely convergent parameters.
Only the exponent μ = -2s with real part -4 will be used. -/
def DLMF : Prop :=
  ∀ (ν : ℕ) (μ : ℂ), -1 < μ.re + (ν:ℝ) → μ.re < -1 →
    (∫ t in Ioi (0:ℝ), (t:ℂ)^μ * bessel ν t) =
      (2:ℂ)^μ * Complex.Gamma (((ν:ℂ)+μ+1)/2) / Complex.Gamma (((ν:ℂ)-μ+1)/2)

variable (J : Instance)

def F (y : ℝ) (z : ℂ) := factorAt J z * (y:ℂ)^(-z)
def Vc (y : ℝ) := ∫ u : ℝ, kernel J u * (y:ℂ)^(-s u)
def Vr (y : ℝ) := (Vc J y).re

theorem weight_nat (n : ℕ) : Vc J n = weightAt J n := by
  simp only [Vc,weightAt,Complex.ofReal_natCast,Complex.cpow_neg,div_eq_mul_inv]

theorem V_nat (n : ℕ) : Vr J n = V J n := by rw [Vr,weight_nat]; rfl

theorem vertical_weight (y : ℝ) : Vc J y = verticalAt 2 (F J y) := by
  simp only [Vc,kernel,s,verticalAt,line,F,Complex.ofReal_ofNat,mul_assoc]

theorem factor_unit (z : ℂ) : factor J 1 z = factorAt J z := by simp [factor]

theorem vertical_shift {y : ℝ} (hy : 0 < y) (h : 2 < ell J) (H : MellinBounds.Inputs) :
    Vc J y - verticalAt (-2) (F J y) = 1 := by
  have hl (t : ℝ) (ht : t ∈ uIcc 2 (-2)) : 0 < ell J + t := by
    have e := ht.1
    rw [min_eq_right (by norm_num : (-2:ℝ) ≤ 2)] at e
    linarith
  have hd (z : ℂ) (hz : z.re ∈ uIcc 2 (-2)) : DifferentiableAt ℂ (F J y) z := by
    have hf := factor_diff J (by decide : 0 < 1) z (hl _ hz)
    rw [show factor J 1 = factorAt J by exact funext (factor_unit J)] at hf
    have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
    exact hf.mul (hi.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))
  have hc : ContinuousOn (fun t : ℝ => MellinBounds.envelope J 1 t * y^(-t)) (uIcc 2 (-2)) :=
    fun t ht => ((envelope_cont J (by decide : 0 < 1) (hl _ ht)).mul
      (by fun_prop (disch := positivity) :
        ContinuousAt (fun b : ℝ => y ^ (-b)) t)).continuousWithinAt
  obtain ⟨t,_,ht⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc
  have hu (z : ℂ) (hz : z.re ∈ uIcc 2 (-2)) : ‖F J y z‖ ≤ MellinBounds.envelope J 1 t * y^(-t) := by
    rw [F,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,← factor_unit]
    exact (mul_le_mul_of_nonneg_right (factor_norm J (by decide : 0 < 1) z (hl _ hz))
      (by positivity)).trans (ht hz)
  rw [vertical_weight,H.shift _ _ (by norm_num) hd ⟨_,hu⟩,if_pos (by norm_num : (-2:ℝ) < 0)]
  simp only [F,← factor_unit,factor_zero,neg_zero,Complex.cpow_zero,mul_one]

theorem exponent (u : ℝ) : (-2*s u).re = -4 := by
  rw [Complex.mul_re,s_re]
  norm_num

theorem bessel_absolute (h : 2 < ell J) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(-2*s u) * bessel (order J) t) (Ioi (0:ℝ)) := by
  have hb : Continuous (bessel (order J)) :=
    continuous_iff_continuousAt.mpr fun t => (bessel_diff _ t).continuousAt
  have hm : Measurable (fun t : ℝ => (t:ℂ)^(-2*s u) * bessel (order J) t) :=
    (Complex.continuous_ofReal.measurable.pow measurable_const).mul
      (Complex.continuous_ofReal.comp hb).measurable
  have hn (t : ℝ) (ht : 0 < t) :
      ‖(t:ℂ)^(-2*s u) * bessel (order J) t‖ = t^(-(4:ℝ)) * |bessel (order J) t| := by
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,exponent,Complex.norm_real,Real.norm_eq_abs]
  have hv : 4 ≤ order J := by
    have hh : (3:ℝ) < order J := by linarith [order_eq J,twice_ell J]
    have : 3 < order J := by exact_mod_cast hh
    omega
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) 1) :=
      integrableOn_const.mpr (Or.inr (by simp))
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨ht₁,ht₂⟩ := ht
    have hj : |bessel (order J) t| ≤ t^4 := by
      apply (Petersson.bessel_power _ _ ht₁).trans
      have hf : (1:ℝ) ≤ ((order J).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
      apply (div_le_self (by positivity) hf).trans
      exact (pow_le_pow_left₀ (by positivity) (show t/2 ≤ t by linarith) _).trans
        (pow_le_pow_of_le_one ht₁.le ht₂ hv)
    rw [hn t ht₁,Real.rpow_neg ht₁.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))
  · apply (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4:ℝ) < -1)
      (zero_lt_one : (0:ℝ) < 1)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    rw [hn t hp]
    exact mul_le_of_le_one_right (by positivity) (Petersson.bessel_unit _ _)

theorem bessel_integral (h : 2 < ell J) (H : DLMF) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(-2*s u) * bessel (order J) t) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), (t:ℂ)^(-2*s u) * bessel (order J) t) =
      (2:ℂ)^(-2*s u) * Complex.Gamma ((ell J:ℂ)-s u) / Complex.Gamma ((ell J:ℂ)+s u) := by
  have ho : (order J:ℝ)+1 = 2*ell J := (order_eq J).trans (twice_ell J)
  have hc : (order J:ℂ)+1 = 2*(ell J:ℂ) := by exact_mod_cast ho
  have ht := H (order J) (-2*s u) (by rw [exponent]; linarith) (by rw [exponent]; norm_num)
  rw [show ((order J:ℂ)+ -2*s u + 1)/2 = (ell J:ℂ) - s u by
        rw [show (order J:ℂ) = 2*(ell J:ℂ)-1 from eq_sub_of_add_eq hc]; ring,
      show ((order J:ℂ)- -2*s u + 1)/2 = (ell J:ℂ) + s u by
        rw [show (order J:ℂ) = 2*(ell J:ℂ)-1 from eq_sub_of_add_eq hc]; ring] at ht
  exact ⟨bessel_absolute J h u,ht⟩


def integrand (d t u : ℝ) :=
  (kernel J u * (d:ℂ)^(-2*s u)) * ((t:ℂ)^(-2*s u) * bessel (order J) t)

theorem product_integrable {d : ℝ} (hd : 0 < d) (h : 2 < ell J) :
    Integrable (integrand J d).uncurry
      ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)) := by
  have hi := ((bessel_absolute J h 0).norm.mul_const (d ^ (-(4:ℝ)))).mul_prod
    (integrable_kernel J).norm
  apply hi.mono'
  · have hk : AEStronglyMeasurable (fun p : ℝ × ℝ => kernel J p.2)
        ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)) :=
      (integrable_kernel J).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hb : Continuous (bessel (order J)) :=
      continuous_iff_continuousAt.mpr fun t => (bessel_diff _ t).continuousAt
    have hm : Measurable (fun p : ℝ × ℝ => -2*s p.2) := by
      unfold s
      fun_prop
    exact (hk.mul ((measurable_const (a := (d:ℂ))).pow hm).aestronglyMeasurable).mul
      ((((Complex.continuous_ofReal.comp continuous_fst).measurable.pow hm).mul
        (Complex.continuous_ofReal.comp (hb.comp continuous_fst)).measurable).aestronglyMeasurable)
  · have ht : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)),
        0 < p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ht] with p hp
    simp only [Function.uncurry,integrand,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hd,Complex.norm_cpow_eq_rpow_re_of_pos hp,exponent]
    exact le_of_eq (by ring)

theorem cpow_square {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (↑(x^2):ℂ)^(-z) = (x:ℂ)^(-2*z) := by
  have h := Complex.cpow_mul_ofReal_nonneg hx.le 2 (-z)
  rw [Real.rpow_two,Complex.ofReal_ofNat, mul_neg,← neg_mul] at h
  exact h.symm

theorem at_scale {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    (∫ u : ℝ, integrand J d t u) = Vc J ((d*t)^2) * bessel (order J) t := by
  unfold Vc
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [integrand,cpow_square (mul_pos hd ht),Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hd.le ht.le]
  ring


def halfScale (r : ℝ) := base J / √r / 2

theorem halfScale_pos {r : ℝ} (hr : 0 < r) : 0 < halfScale J r :=
  div_pos (div_pos (base_pos J) (by positivity)) zero_lt_two

theorem cpow_cancel {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (base J:ℂ)^z * ((halfScale J r:ℂ)^(-2*z) * (2:ℂ)^(-2*z)) =
      (base J:ℂ)^(-z) * (r:ℂ)^z := by
  have hb := base_pos J
  have hd := halfScale_pos J hr
  have eq : (halfScale J r * 2)^2 * r = (base J)^2 := by
    unfold halfScale
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), div_pow, Real.sq_sqrt hr.le,
      div_mul_cancel₀ _ hr.ne']
  have e : ((halfScale J r:ℂ)^(-2*z) * (2:ℂ)^(-2*z)) * (r:ℂ)^(-z) =
      (base J:ℂ)^(-2*z) := by
    have h := congrArg (fun t : ℝ => (t:ℂ)^(-z)) eq
    dsimp only at h
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) hr.le,
      cpow_square (mul_pos hd zero_lt_two),cpow_square hb,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hd.le zero_le_two,Complex.ofReal_ofNat] at h
    exact h
  apply mul_right_cancel₀ (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne')) : (r:ℂ)^(-z) ≠ 0)
  rw [mul_assoc,e,mul_assoc,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne'),
    add_neg_cancel,Complex.cpow_zero,mul_one,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb.ne'),
    show z + -2*z = -z by ring]

theorem factor_at (z : ℂ) : factorAt J z =
    (base J:ℂ)^z * Complex.Gamma ((ell J:ℂ)+z) / Complex.Gamma (ell J) := by
  simp [factorAt,base,ell]

theorem inner_transform {r : ℝ} (hr : 0 < r) (h : 2 < ell J) (H : DLMF) (u : ℝ) :
    (∫ t in Ioi (0:ℝ), integrand J (halfScale J r) t u) = -(g (-s u) * F J r (-s u)) := by
  have hne : Complex.Gamma ((ell J:ℂ)+s u) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.ofReal_re,s_re]; linarith)
  unfold integrand
  rw [integral_const_mul,(bessel_integral J h H u).2, kernel,F,reflect,factor_at,factor_at,
    neg_neg,neg_mul (g (s u)),neg_neg,← sub_eq_add_neg]
  calc
    _ = g (s u) * (((base J:ℂ)^s u * ((halfScale J r:ℂ)^(-2*s u) * (2:ℂ)^(-2*s u))) *
        Complex.Gamma ((ell J:ℂ) - s u) / Complex.Gamma (ell J)) := by
      have hc : Complex.Gamma (ell J) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simpa using ell_pos J)
      field_simp
      ring
    _ = _ := by rw [cpow_cancel J hr]; ring

/-- Fubini is justified on the product, including the small-argument
Bessel range. Reflection changes the orientation in the pole kernel. -/
theorem transformed {r : ℝ} (hr : 0 < r) (h : 2 < ell J) (H : DLMF)
    (hc : MellinBounds.Inputs) :
    (∫ t in Ioi (0:ℝ), Vc J ((halfScale J r*t)^2) * bessel (order J) t) =
      1 - Vc J r := by
  have hi := integral_integral_swap (f := integrand J (halfScale J r))
    (product_integrable J (halfScale_pos J hr) h)
  have he (t : ℝ) : -s t = line (-2) (-t) := by simp [s,line,add_comm]
  have hv : (∫ u : ℝ, g (-s u) * F J r (-s u)) = verticalAt (-2) (F J r) := by
    simp_rw [he]
    exact integral_neg_eq_self (fun t => g (line (-2) t) * F J r (line (-2) t)) _
  simp_rw [inner_transform J hr h H,integral_neg,hv] at hi
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => (at_scale J (halfScale_pos J hr) ht).symm)) ?_
  exact hi.trans (by rw [← vertical_shift J hr h hc]; ring)


theorem substitution {d : ℝ} (hd : 0 < d) (A B : ℝ → ℂ)
    (he : ∀ t : ℝ, 0 < t → A ((d*t)^2) = B t / ((d*t:ℝ):ℂ)) :
    (∫ y in Ioi (0:ℝ), A y) = (2:ℂ) * d * ∫ t in Ioi (0:ℝ), B t := by
  let G := fun t : ℝ => (2*t) • A (t^2)
  have hg : (∫ t in Ioi (0:ℝ), G t) = ∫ y in Ioi (0:ℝ), A y := by
    simpa [G,Real.rpow_two,show (2:ℝ)-1=1 by norm_num] using
      (integral_comp_rpow_Ioi_of_pos (g := A) (by norm_num : (0:ℝ) < 2))
  have hi := integral_comp_mul_left_Ioi G 0 hd
  rw [mul_zero,hg] at hi
  have h₂ : (∫ t in Ioi (0:ℝ), G (d*t)) = (2:ℂ) * ∫ t in Ioi (0:ℝ), B t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    dsimp only [G]
    rw [he t ht,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos hd ht).ne')]
  rw [h₂,Complex.real_smul,Complex.ofReal_inv] at hi
  have hh := congrArg (fun z => (d:ℂ)*z) hi.symm
  dsimp only at hh
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd.ne')] at hh
  rw [hh]
  ring

theorem complex_complement {r : ℝ} (hr : 0 < r) (h : 2 < ell J) (H : DLMF)
    (hc : MellinBounds.Inputs) :
    (∫ y in Ioi (0:ℝ), Vc J y * bessel (order J) (4*π*√(r*y)/J.D.q) / (√y:ℝ)) =
      ((J.D.q/(2*π*√r):ℝ):ℂ) * (1 - Vc J r) := by
  let d := halfScale J r
  have hd : 0 < d := halfScale_pos J hr
  let A := fun y => Vc J y * bessel (order J) (4*π*√(r*y)/J.D.q) / (√y:ℝ)
  let B := fun t => Vc J ((d*t)^2) * bessel (order J) t
  have he (t : ℝ) (ht : 0 < t) : A ((d*t)^2) = B t / ((d*t:ℝ):ℂ) := by
    have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
    have hs : 4*π*(√r*(d*t))/J.D.q = t := by
      unfold d halfScale base
      field_simp
      ring
    unfold A B
    rw [Real.sqrt_mul hr.le,Real.sqrt_sq (mul_pos hd ht).le,hs]
  have hk : (2:ℂ)*d = ((J.D.q/(2*π*√r):ℝ):ℂ) := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul]
    congr 1
    unfold d halfScale base
    ring
  exact (substitution hd A B he).trans
    (congrArg₂ (· * ·) hk (transformed J hr h H hc))


open ComplexConjugate

theorem real_weight {y : ℝ} (hy : 0 ≤ y) : (Vr J y:ℂ) = Vc J y := by
  apply Complex.conj_eq_iff_re.mp
  have hs (t : ℝ) : conj (s t) = s (-t) := by simp [s,map_ofNat]
  have hg (z : ℂ) : conj (g z) = g (conj z) := by simp [g,← Complex.exp_conj,map_ofNat]
  have he (z : ℂ) : conj ((y:ℂ)^z) = (y:ℂ)^(conj z) := by
    rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hy]; exact Real.pi_ne_zero.symm),
      Complex.conj_ofReal]
  have hf (z : ℂ) : conj (factorAt J z) = factorAt J (conj z) := by
    simpa only [factor_unit] using factor_conj J 1 z
  rw [Vc,← integral_conj]
  simp_rw [kernel,map_mul,hg,hf,he,map_neg,hs]
  exact integral_neg_eq_self (fun t => g (s t) * factorAt J (s t) * (y:ℂ)^(-s t)) _

/-- Formula (5.5) for r = vx, including the real argument in the Mellin weight. -/
theorem bessel_complement {r : ℝ} (hr : 0 < r) (h : 4 < Sieve.K J)
    (H : DLMF) (hc : MellinBounds.Inputs) :
    (∫ y in Ioi (0:ℝ), Vr J y * bessel (order J) (4*π*√(r*y)/J.D.q) / √y) =
      J.D.q / (2*π*√r) * (1 - Vr J r) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    real_weight J hr.le,← complex_complement J hr (by linarith [twice_ell J]) H hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [Complex.ofReal_div,Complex.ofReal_mul,real_weight J (le_of_lt hy)]


/-- Absolute integrability of the original y-integrand follows from
the product majorant. It needs no transform identity or contour rule. -/
theorem absolute {r : ℝ} (hr : 0 < r) (h : 4 < Sieve.K J) :
    IntegrableOn (fun y : ℝ => Vr J y * bessel (order J) (4*π*√(r*y)/J.D.q) / √y)
      (Ioi (0:ℝ)) := by
  let d := halfScale J r
  have hd : 0 < d := halfScale_pos J hr
  let A := fun y => Vr J y * bessel (order J) (4*π*√(r*y)/J.D.q) / √y
  have hi := (product_integrable J hd (by linarith [twice_ell J])).integral_prod_left
  have hu : IntegrableOn (fun t => Vr J ((d*t)^2) * bessel (order J) t) (Ioi (0:ℝ)) := by
    apply hi.re.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Function.uncurry]
    rw [at_scale J hd ht]
    change (Vc J ((d*t)^2) * (bessel (order J) t:ℂ)).re = _
    simp [Vr,Complex.mul_re]
  have he : IntegrableOn (fun t => (d*t)*A ((d*t)^2)) (Ioi (0:ℝ)) := by
    apply hu.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
    have hs : 4*π*(√r*(d*t))/J.D.q = t := by
      unfold d halfScale base
      field_simp
      ring
    dsimp only [A]
    rw [Real.sqrt_mul hr.le,Real.sqrt_sq (mul_pos hd ht).le,hs,
      mul_div_cancel₀ _ (mul_pos hd ht).ne']
  have hp := (integrableOn_Ioi_comp_mul_left_iff (fun t => t*A (t^2)) 0 hd).mp he
  apply (integrableOn_Ioi_comp_rpow_iff' A (by norm_num : (2:ℝ) ≠ 0)).mp
  simpa [Real.rpow_two,show (2:ℝ)-1=1 by norm_num,smul_eq_mul] using hp

end QuadraticTwists.Arithmetic.Complement

namespace QuadraticTwists.Arithmetic.Complement
open Real Filter MeasureTheory Set Functional MellinBounds
open Petersson (bessel order)
variable (J : Instance)

def I₀ (u v : ℝ) :=
  ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ),
    Vr J (u*x)*Vr J y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)

def G (u v x : ℝ) := Vr J (u*x)*(1 - Vr J (v*x))/x

theorem slice {v x : ℝ} (hx : 0 < x) (u y : ℝ) :
    Vr J (u*x)*Vr J y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q) =
    Vr J (u*x)/√x * (Vr J y * bessel (order J) (4*π*√(v*x*y)/J.D.q) / √y) := by
  rw [Real.sqrt_mul hx.le]
  ring

theorem zero_integral {v : ℝ} (hv : 0 < v) (u : ℝ) (h : 4 < Sieve.K J)
    (H : DLMF) (hc : MellinBounds.Inputs) :
    I₀ J u v = J.D.q / (2*π*√v) * ∫ x in Ioi (0:ℝ), G J u v x := by
  unfold I₀
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  dsimp only
  simp_rw [slice J (v:=v) hx' u, integral_const_mul, bessel_complement J (mul_pos hv hx') h H hc]
  rw [Real.sqrt_mul hv.le]
  unfold G
  field_simp
  ring_nf
  rw [Real.sq_sqrt hx'.le]
  ring

open Poisson
/-- One divisor pair in (5.6), with the arithmetic coefficient supplied
by the complete Gauss sum calculation. The iterated integral is in
the order displayed in (5.5). -/
theorem contribution (D : Primitive) [NeZero D.q] (hq : D.q = J.D.q)
    (hs : (-1:ℂ)^J.F.halfWeight * D.χ (-1) = 1)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : 4 < Sieve.K J) (H : DLMF)
    (hc : MellinBounds.Inputs) :
    4*D.χ u / (√(u:ℝ):ℂ) * (2*(π:ℂ)*(-1:ℂ)^J.F.halfWeight) *
        P D.q (individual D) (individual D) v 0 0 * I₀ J u v =
    4*D.χ ((u:ℤ)*v) / (√((u:ℝ)*v):ℂ) * (TraceError.cq J.D:ℂ) *
      ((∫ x in Ioi (0:ℝ), G J u v x):ℝ) := by
  rw [square_zero additive,zero_integral J (by exact_mod_cast hv : 0 < (v:ℝ)) u h H hc]
  rw [map_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  unfold TraceError.cq
  rw [hq]
  push_cast
  have hn : (J.D.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr J.D.positive.ne'
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu' : (√(u:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hv' : (√(v:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  conv_rhs => rw [← one_mul ( _ * _ ),← hs]
  ring

end QuadraticTwists.Arithmetic.Complement

namespace QuadraticTwists.Arithmetic.Complement
open Real MeasureTheory Set MellinBounds Poisson Finset

theorem zero_frequency (J : Instance) (D : Primitive) [NeZero D.q] (hq : D.q = J.D.q)
    (hs : (-1:ℂ)^J.F.halfWeight * D.χ (-1) = 1)
    (r : ℕ) (h : 4 < Sieve.K J) (H : DLMF) (hc : MellinBounds.Inputs) :
    (∑ d ∈ r.divisorsAntidiagonal,
      4*D.χ d.1 / (√(d.1:ℝ):ℂ) * (2*(π:ℂ)*(-1:ℂ)^J.F.halfWeight) *
        P D.q (individual D) (individual D) d.2 0 0 * I₀ J d.1 d.2) =
      4*D.χ r / (√(r:ℝ):ℂ) * (TraceError.cq J.D:ℂ) *
        ∑ d ∈ r.divisorsAntidiagonal, ((∫ x in Ioi (0:ℝ), G J d.1 d.2 x):ℝ) := by
  rw [Complex.ofReal_sum,Finset.mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hu := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd)
  have hv := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd)
  rw [contribution J D hq hs hu hv h H hc,← Nat.cast_mul,← Nat.cast_mul,
    (Nat.mem_divisorsAntidiagonal.mp hd).1]

end QuadraticTwists.Arithmetic.Complement
