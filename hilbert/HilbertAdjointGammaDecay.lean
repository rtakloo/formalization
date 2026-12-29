import HilbertAdjointMellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Complex.ExponentialBounds

/-! §29, lines 6945–6959. A variable number of recurrence steps gives
uniform exponential decay across the contour strip, with explicit
bounds on the two discarded vertical tails. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Set
set_option maxHeartbeats 700000

theorem adjoint_gamma_steps (s : ℂ) (h : 0 < |s.im|) (n : ℕ) :
    |s.im|^n * ‖Gamma s‖ ≤ ‖Gamma (s+n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : (s+n).im = s.im := by simp
    have hn : s+n ≠ 0 := fun e => by simp [← hi,e] at h
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one _ hn,norm_mul,pow_succ',mul_assoc]
    exact mul_le_mul (hi ▸ abs_im_le_norm (s+n)) ih (by positivity) (norm_nonneg _)

theorem adjoint_gamma_strip (s : ℂ) (hl : -1/8 ≤ s.re) (hu : s.re ≤ 1)
    (ht : 12 ≤ |s.im|) : ‖Gamma s‖ ≤ Real.exp (-|s.im|/4) := by
  let n := ⌊|s.im|/3⌋₊
  have hp : 0 < |s.im| := by linarith
  have hn : (n:ℝ) ≤ |s.im|/3 := Nat.floor_le (by positivity)
  have hm : |s.im|/3 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : 2 ≤ (s+n).re := by rw [add_re,natCast_re]; linarith
  have hb : (s+n).re ≤ (n:ℝ)+1 := by rw [add_re,natCast_re]; linarith
  have h : |s.im|^n * ‖Gamma s‖ ≤ (n:ℝ)^n := by
    refine (adjoint_gamma_steps s hp n).trans ((adjoint_gamma_majorant _ (by linarith)).trans ?_)
    refine (Real.Gamma_strictMonoOn_Ici.monotoneOn ha (ha.trans hb) hb).trans ?_
    rw [Real.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_le_pow n
  have he : (1/3:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  calc
    ‖Gamma s‖ ≤ ((n:ℝ) / |s.im|)^n := by
      rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
      exact h
    _ ≤ (Real.exp (-1))^n :=
      pow_le_pow_left₀ (by positivity) (((div_le_iff₀ hp).mpr (by linarith)).trans he) _
    _ ≤ Real.exp (-|s.im|/4) := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      linarith

theorem adjoint_gamma_kernel (s : ℂ) (hl : -1/8 ≤ s.re) (hu : s.re ≤ 1)
    (ht : 12 ≤ |s.im|) (Y : ℝ) (hy : 1 ≤ Y) (a : ℂ) (M : ℝ) (hm : ‖a‖ ≤ M) :
    ‖a * (Y:ℂ)^s * Gamma s‖ ≤ M * Y * Real.exp (-|s.im|/4) := by
  rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  have hY := Real.rpow_le_rpow_of_exponent_le hy hu
  rw [Real.rpow_one] at hY
  have hM := (norm_nonneg _).trans hm
  exact mul_le_mul (mul_le_mul hm hY (Real.rpow_nonneg (by linarith) _) hM)
    (adjoint_gamma_strip s hl hu ht) (norm_nonneg _) (mul_nonneg hM (by linarith))

theorem adjoint_gamma_tails (σ : ℝ) (hl : -1/8 ≤ σ) (hu : σ ≤ 1)
    (T : ℝ) (ht : 12 ≤ T) (Y : ℝ) (hy : 1 ≤ Y)
    (A : ℝ → ℂ) (M : ℝ) (hm : ∀ t, T ≤ |t| → ‖A t‖ ≤ M) :
    let f := fun t : ℝ => A t * (Y:ℂ)^((σ:ℂ)+t*I) * Gamma ((σ:ℂ)+t*I)
    ‖∫ t in Ioi T, f t‖ + ‖∫ t in Iic (-T), f t‖ ≤
      8 * M * Y * Real.exp (-T/4) := by
  intro f
  have bound (t : ℝ) (h : T ≤ |t|) : ‖f t‖ ≤ M * Y * Real.exp (-|t|/4) := by
    simpa only [f,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using
      adjoint_gamma_kernel ((σ:ℂ)+t*I) (by simpa) (by simpa) (by simpa using ht.trans h)
        Y hy (A t) M (hm t h)
  have hp : ‖∫ t in Ioi T, f t‖ ≤ M * Y * (-Real.exp ((-1/4)*T) / (-1/4)) := by
    rw [← integral_exp_mul_Ioi (by norm_num : (-1/4:ℝ) < 0),← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (by norm_num) T).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    change T < t at h
    have e := bound t (h.le.trans (le_abs_self t))
    rwa [abs_of_pos (by linarith : 0 < t),show -t/4 = (-1/4)*t by ring] at e
  have hn : ‖∫ t in Iic (-T), f t‖ ≤ M * Y * (Real.exp ((1/4)*(-T)) / (1/4)) := by
    rw [← integral_exp_mul_Iic (by norm_num : (0:ℝ) < 1/4),← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic (by norm_num) (-T)).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t h
    change t ≤ -T at h
    have e := bound t ((show T ≤ -t by linarith).trans (neg_le_abs t))
    rwa [abs_of_neg (by linarith : t < 0),show - -t/4 = (1/4)*t by ring] at e
  refine (add_le_add hp hn).trans_eq ?_
  rw [show (-1/4)*T = -T/4 by ring,show (1/4)*(-T) = -T/4 by ring]
  ring

theorem adjoint_gamma_horizontal (a b : ℝ) (ha : -1/8 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (t : ℝ) (ht : 12 ≤ |t|) (Y : ℝ) (hy : 1 ≤ Y)
    (A : ℝ → ℂ) (M : ℝ) (hm : ∀ x ∈ Icc a b, ‖A x‖ ≤ M) :
    ‖∫ x in a..b, A x * (Y:ℂ)^((x:ℂ)+t*I) * Gamma ((x:ℂ)+t*I)‖ ≤
      M * Y * Real.exp (-|t|/4) * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hab] at hx
  simpa using adjoint_gamma_kernel ((x:ℂ)+t*I) (by simpa using ha.trans hx.1.le)
    (by simpa using hx.2.trans hb) (by simpa) Y hy (A x) M (hm x ⟨hx.1.le,hx.2⟩)

theorem adjoint_gamma_log_height {K : ℝ} (hK : 1 ≤ K) (c d : ℝ)
    (h : 4 * (c + 1/16 + d) ≤ Real.log K) :
    K^c * K^(1/16:ℝ) * Real.exp (-(Real.log K)^2/4) ≤ K^(-d) := by
  have hp : 0 < K := by linarith
  rw [← Real.rpow_add hp,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,
    ← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h (Real.log_nonneg hK)]

end QuadraticTwists.Hilbert.Hecke
