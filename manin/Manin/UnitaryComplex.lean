import Manin.UnitaryReal
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! A14. At a complex place Tate's multiplicative density is twice
ordinary area divided by squared radius. The angular integral contributes
2π and the radial integral is the half-line Gaussian of A13. -/

namespace Manin

open MeasureTheory MeasureTheory.Measure Set
open scoped Real

private theorem polar_radial (f : ℝ → ℂ) :
    (∫ z : ℂ, f ‖z‖) = (∫ r : ℝ in Ioi 0, (r : ℂ) * f r) * (2 * (π : ℂ)) := by
  have ha : (∫ _θ : ℝ in Ioo (-π) π, (1 : ℂ)) = 2 * (π : ℂ) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
      sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, ← ha,
    ← setIntegral_prod_mul, volume_eq_prod]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  rw [Complex.norm_polarCoord_symm, abs_of_pos (mem_Ioi.mp hp.1), Complex.real_smul, mul_one]

private theorem angular_shift_pos {s : ℂ} (hs : 1 < s.re) (m : ℤ) (t : ℝ) :
    0 < (s + (m.natAbs : ℂ) / 2 + Complex.I * t).re := by
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, add_zero]
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans hs) (div_nonneg (Nat.cast_nonneg _) zero_le_two)

private theorem radial_power (m : ℤ) (t : ℝ) (s : ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ((r : ℂ) ^ m.natAbs * (Real.exp (-2 * π * r ^ 2) : ℂ) *
      ((r ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * t) * 2 / ((r ^ 2 : ℝ) : ℂ)) =
    2 * ((r : ℂ) ^ (2 * (s + (m.natAbs : ℂ) / 2 + Complex.I * t) - 1) *
      (Real.exp (-(2 * π) * r ^ 2) : ℂ)) := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [neg_mul (2 : ℝ) π, Complex.ofReal_pow, sq (r : ℂ),
    Complex.mul_cpow_ofReal_nonneg hr.le hr.le, Complex.cpow_sub _ _ h, Complex.cpow_one,
    show 2 * (s + (m.natAbs : ℂ) / 2 + Complex.I * t) =
      (m.natAbs : ℂ) + ((s + Complex.I * t) + (s + Complex.I * t)) by ring,
    Complex.cpow_add (m.natAbs : ℂ) _ h, Complex.cpow_natCast,
    Complex.cpow_add (s + Complex.I * t) (s + Complex.I * t) h]
  field_simp
  ring

/-- Deligne's complex factor includes a 2. The remaining factor is π. -/
theorem unitary_complex_mellin {s : ℂ} (hs : 1 < s.re) (m : ℤ) (t : ℝ) :
    (∫ z : ℂ, (‖z‖ : ℂ) ^ m.natAbs * (Real.exp (-2 * π * ‖z‖ ^ 2) : ℂ) *
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * t) * 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)) =
    (π : ℂ) * Complex.Gammaℂ (s + (m.natAbs : ℂ) / 2 + Complex.I * t) := by
  let w := s + (m.natAbs : ℂ) / 2 + Complex.I * t
  have hw : 0 < (2 * w).re := by
    rw [two_mul, Complex.add_re]
    exact add_pos (angular_shift_pos hs m t) (angular_shift_pos hs m t)
  have h := unitary_half_gaussian hw (mul_pos zero_lt_two Real.pi_pos)
  rw [show -(2 * w) / 2 = -w by ring, show 2 * w / 2 = w by ring,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  rw [polar_radial (fun r => (r : ℂ) ^ m.natAbs * (Real.exp (-2 * π * r ^ 2) : ℂ) *
    ((r ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * t) * 2 / ((r ^ 2 : ℝ) : ℂ))]
  calc
    _ = (2 * ∫ r : ℝ in Ioi 0, (r : ℂ) ^ (2 * w - 1) *
        (Real.exp (-(2 * π) * r ^ 2) : ℂ)) * (2 * (π : ℂ)) := by
      rw [← integral_const_mul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr => radial_power m t s (mem_Ioi.mp hr)
    _ = (π : ℂ) * Complex.Gammaℂ w := by rw [h, Complex.Gammaℂ]; ring

theorem unitary_complex_integral {s : ℂ} (hs : 1 < s.re) (m : ℤ) (t : ℝ) :
    unitaryComplexIntegral m t s =
      (π : ℂ) * Complex.Gammaℂ (s + (m.natAbs : ℂ) / 2 + Complex.I * t) := by
  rw [← unitary_complex_mellin hs m t, unitaryComplexIntegral]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitary_complex_phase m hz]

theorem unitary_complex_integrable {s : ℂ} (hs : 1 < s.re) (m : ℤ) (t : ℝ) :
    Integrable (fun z : ℂ => (z / (‖z‖ : ℂ)) ^ m * unitaryComplexGaussian m z *
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * t) * 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  apply Integrable.of_integral_ne_zero
  refine (unitary_complex_integral hs m t).trans_ne
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_)
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  have h := angular_shift_pos hs m t
  refine mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h) (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
  rw [Complex.add_re, Complex.one_re]
  exact add_pos h one_pos

theorem unitary_mellin_all : UnitaryMellin :=
  fun _ hs => ⟨unitary_real_mellin hs, unitary_complex_mellin hs⟩

theorem unitary_arch_integral {K : Type} [Field K] [NumberField K] (d : UnitaryArchData K)
    {s : ℂ} (hs : 1 < s.re) : unitaryArchIntegral d s = unitaryGamma d s :=
  unitary_mellin d unitary_mellin_all hs

end Manin
