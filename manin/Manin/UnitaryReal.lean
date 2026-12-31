import Manin.UnitaryMellin
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A13. Mellin transforms of the real Gaussian tests. The half-line
calculation also applies to the radial variable at a complex place. -/

namespace Manin

open MeasureTheory Set
open scoped Real

/-- Substituting the square and scaling by b leave the Gamma integral. -/
theorem unitary_half_gaussian {w : ℂ} (hw : 0 < w.re) {b : ℝ} (hb : 0 < b) :
    (2 : ℂ) * (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (w - 1) * (Real.exp (-b * x ^ 2) : ℂ)) =
      (b : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
  let f := fun u : ℝ => (Real.exp (-u) : ℂ)
  have hg : Complex.Gamma (w / 2) = mellin f (w / 2) := by
    have hw' : 0 < (w / 2).re := by
      rw [Complex.div_ofNat_re]
      exact div_pos hw zero_lt_two
    rw [Complex.Gamma_eq_integral hw', Complex.GammaIntegral_eq_mellin]
  have h := mellin_comp_rpow (fun t => f (b * t)) w 2
  rw [Complex.ofReal_ofNat, mellin_comp_mul_left f _ hb, ← hg, abs_of_pos zero_lt_two,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul, ← neg_div] at h
  have he : (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (w - 1) * (Real.exp (-b * x ^ 2) : ℂ)) =
      mellin (fun t => f (b * t ^ (2 : ℝ))) w := by
    simp only [mellin, f, Real.rpow_two, neg_mul, smul_eq_mul]
  rw [he, h, mul_inv_cancel_left₀ two_ne_zero]

/-- A nonzero half-integral certifies integrability on both half-lines
for an even function, including when its value at zero is assigned by hand. -/
private theorem real_even_integral (f : ℝ → ℂ) (he : ∀ x, f (-x) = f x)
    {a : ℂ} (ha : a ≠ 0) (hp : (2 : ℂ) * (∫ x in Ioi (0 : ℝ), f x) = a) :
    (∫ x, f x) = a := by
  have hneg := integral_comp_neg_Ioi 0 f
  simp only [he, neg_zero] at hneg
  have hn : (∫ x in Ioi (0 : ℝ), f x) ≠ 0 := right_ne_zero_of_mul (hp.trans_ne ha)
  have hi : IntegrableOn f (Ioi 0) := Integrable.of_integral_ne_zero hn
  have hj : IntegrableOn f (Iic 0) := Integrable.of_integral_ne_zero (hneg.symm.trans_ne hn)
  calc
    _ = (∫ x in Iic (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hj hi,
        Iic_union_Ioi, Measure.restrict_univ]
    _ = a := by rw [← hneg, ← two_mul, hp]

private theorem real_shift_pos {s : ℂ} (hs : 1 < s.re) (δ : Bool) (t : ℝ) :
    0 < (s + δ.toNat + Complex.I * t).re := by
  simp only [Complex.add_re, Complex.natCast_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
    add_zero]
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans hs) (Nat.cast_nonneg _)

/-- The real assertion in UnitaryMellin, with dx/|x|. Only the positive
half-line is used to combine the powers, so there is no division by zero. -/
theorem unitary_real_mellin {s : ℂ} (hs : 1 < s.re) (δ : Bool) (t : ℝ) :
    (∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ δ.toNat * (Real.exp (-π * x ^ 2) : ℂ) *
      ((|x| : ℝ) : ℂ) ^ (s + Complex.I * t) / ((|x| : ℝ) : ℂ)) =
        Complex.Gammaℝ (s + δ.toNat + Complex.I * t) := by
  have hw := real_shift_pos hs δ t
  refine real_even_integral _ (fun x => by simp only [abs_neg, neg_sq])
    (Complex.Gammaℝ_ne_zero_of_re_pos hw) ?_
  rw [Complex.Gammaℝ_def, ← unitary_half_gaussian hw Real.pi_pos]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
  rw [abs_of_pos (mem_Ioi.mp hx), Complex.cpow_sub _ _ h, Complex.cpow_one,
    show s + δ.toNat + Complex.I * t = (δ.toNat : ℂ) + (s + Complex.I * t) by ring,
    Complex.cpow_add (δ.toNat : ℂ) (s + Complex.I * t) h, Complex.cpow_natCast]
  ring

theorem unitary_real_integral {s : ℂ} (hs : 1 < s.re) (δ : Bool) (t : ℝ) :
    unitaryRealIntegral δ t s = Complex.Gammaℝ (s + δ.toNat + Complex.I * t) := by
  simpa only [unitaryRealIntegral, unitary_real_phase] using unitary_real_mellin hs δ t

theorem unitary_real_integrable {s : ℂ} (hs : 1 < s.re) (δ : Bool) (t : ℝ) :
    Integrable (fun x : ℝ => (Real.sign x : ℂ) ^ δ.toNat * unitaryRealGaussian δ x *
      ((|x| : ℝ) : ℂ) ^ (s + Complex.I * t) / ((|x| : ℝ) : ℂ)) := by
  exact Integrable.of_integral_ne_zero ((unitary_real_integral hs δ t).trans_ne
    (Complex.Gammaℝ_ne_zero_of_re_pos (real_shift_pos hs δ t)))

end Manin
