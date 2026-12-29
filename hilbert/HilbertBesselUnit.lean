import HilbertWWOrbitals
import Mathlib.Analysis.Fourier.AddCircle

/-! §§24–25. Extract the WW Bessel series as a Fourier coefficient on ℝ/ℤ. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory AddCircle Complex Filter
open scoped ComplexConjugate

theorem bessel_fourier_pow (x : UnitAddCircle) (i : ℤ) (k : ℕ) :
    fourier i x ^ k = fourier (k*i) x := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, fourier_zero]
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, fourier_add]

theorem bessel_expansion {f : UnitAddCircle → ℂ} (hf : Continuous f) (z : ℂ) (i : ℤ) :
    HasSum (fun k : ℕ => z^k / k.factorial * ∫ x, f x * fourier (k*i) x ∂haarAddCircle)
      (∫ x, f x * exp (z * fourier i x) ∂haarAddCircle) := by
  let g := fun (k : ℕ) (x : UnitAddCircle) => f x * ((z * fourier i x)^k / k.factorial)
  let B := fun (k : ℕ) (x : UnitAddCircle) => ‖f x‖ * ‖z^k / (k.factorial:ℂ)‖
  have hs := NormedSpace.norm_expSeries_div_summable ℂ z
  have he (x : UnitAddCircle) : HasSum (fun k => g k x) (f x * exp (z * fourier i x)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℂ (z * fourier i x)).mul_left _
  have hm (k : ℕ) : AEStronglyMeasurable (g k) haarAddCircle := by
    exact (show Continuous (g k) by unfold g; fun_prop).aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ x ∂haarAddCircle, ‖g k x‖ ≤ B k x := by
    filter_upwards with x
    simp [g, B, norm_mul, norm_div, norm_pow]
  have hi : Integrable (fun x => ∑' k, B k x) haarAddCircle := by
    simp only [B,tsum_mul_left]
    exact (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm.mul_const _
  have h := hasSum_integral_of_dominated_convergence B hm hb
    (Eventually.of_forall fun x => hs.mul_left ‖f x‖) hi (Eventually.of_forall he)
  refine h.congr_fun fun k => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold g
  rw [mul_pow,bessel_fourier_pow]
  ring

theorem bessel_pos_coeff (z : ℂ) (n : ℕ) :
    (∫ x : UnitAddCircle, fourier (-(n:ℤ)) x * exp (z * fourier 1 x) ∂haarAddCircle) =
      z^n / n.factorial := by
  rw [← (bessel_expansion (fourier (-(n:ℤ))).continuous z 1).tsum_eq, tsum_eq_single n]
  · simp only [mul_one, ← fourier_add, neg_add_cancel, fourier_zero, integral_const,
      measureReal_univ_eq_one, one_smul]
  · intro k hk
    simp only [mul_one, ← fourier_add]
    have h : -(n:ℤ) + k ≠ 0 := by omega
    rw [integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (fourier_add_half_inv_index h (show (0:ℝ) < 1 by norm_num)), mul_zero]

theorem bessel_circle_sum (z : ℂ) (n : ℕ) :
    HasSum (besselTerm n z)
      (∫ x : UnitAddCircle, fourier (-(n:ℤ)) x * exp (z * fourier 1 x) *
        exp (-z * fourier (-1) x) ∂haarAddCircle) := by
  let f := fun x : UnitAddCircle => fourier (-(n:ℤ)) x * exp (z * fourier 1 x)
  have hf : Continuous f := by unfold f; fun_prop
  refine (bessel_expansion hf (-z) (-1)).congr_fun fun m => ?_
  have e (x : UnitAddCircle) :
      f x * fourier (m * (-1:ℤ)) x =
        fourier (-((↑(n+m:ℕ)):ℤ)) x * exp (z * fourier 1 x) := by
    unfold f
    rw [mul_right_comm, ← fourier_add, Nat.cast_add, neg_add, mul_neg_one]
  simp_rw [e, bessel_pos_coeff]
  unfold besselTerm
  rw [show 2*m+n = m+(n+m) by omega, pow_add, neg_eq_neg_one_mul z, mul_pow]
  ring

theorem jSeries_unit_bound (n : ℕ) (r : ℝ) : ‖jSeries n r‖ ≤ 1 := by
  rw [jSeries, (bessel_circle_sum (freq*r) n).tsum_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h (x : UnitAddCircle) :
      ‖fourier (-(n:ℤ)) x * exp (freq*r * fourier 1 x) *
        exp (-(freq*r) * fourier (-1) x)‖ = 1 := by
    rw [mul_assoc, ← exp_add, norm_mul, norm_exp, fourier_neg (n := 1)]
    simp [freq, mul_re, mul_im]
  simp_rw [h]
  simp

end QuadraticTwists.Hilbert.Hecke
