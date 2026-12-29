import HilbertWWOrbitals
import HilbertAbsoluteSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! §25, v1 lines 5641–5648. A Sonine integral from order zero to
positive integer order, obtained from the defining series and the
Euler beta integral. The absolute majorant precedes integration. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real
local notation "S" => Set.Ioc (0:ℝ) 1
local notation "μ" => (volume.restrict S : Measure ℝ)
set_option maxHeartbeats 1300000

theorem bessel_beta_moment (m n : ℕ) :
    (∫ t : ℝ in S, (t:ℂ)^m * (1-(t:ℂ))^n) =
      (m.factorial:ℂ) * n.factorial / (n+1+m).factorial := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(m:ℂ)+1) (t:=(n:ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  rw [show (m:ℂ)+1+(n+1) = ((n+1+m:ℕ):ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial,Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one] at h
  simp only [add_sub_cancel_right,Complex.cpow_natCast] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),mul_comm]
  exact h.symm

theorem bessel_sonine (n : ℕ) (r : ℝ) :
    jSeries (n+1) r = (freq*r)^(n+1) / (n.factorial:ℂ) *
      ∫ t : ℝ in S, jSeries 0 (r*√t) * (1-(t:ℂ))^n := by
  let z := freq*r
  let f := fun m : ℕ => fun t : ℝ =>
    besselTerm 0 z m * ((t:ℂ)^m * (1-(t:ℂ))^n)
  have hi (m) : Integrable (f m) μ :=
    (show Continuous (f m) by unfold f; fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Summable fun m => ∫ t, ‖f m t‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      ?_ (Real.summable_pow_div_factorial (‖z‖^2))
    intro m
    have h : ∀ᵐ t ∂μ, ‖f m t‖ ≤ (‖z‖^2)^m / m.factorial := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : ‖(t:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_of_nonneg ht.1.le]; exact ht.2
      have h2 : ‖1-(t:ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        linarith [ht.1]
      unfold f
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
      · rw [norm_mul,norm_pow,norm_pow]
        exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h1) (by positivity)
          (pow_le_one₀ (norm_nonneg _) h2)
      simp only [besselTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
        one_mul,add_zero,zero_add,Complex.norm_natCast,pow_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos m))
    refine (integral_mono_ae (hi m).norm (integrable_const _) h).trans_eq ?_
    simp [integral_const,Measure.real,Real.volume_Ioc]
  have he : (fun t : ℝ => jSeries 0 (r*√t) * (1-(t:ℂ))^n) =ᵐ[μ]
      fun t => ∑' m, f m t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [jSeries,← tsum_mul_right]
    apply tsum_congr
    intro m
    simp only [f,besselTerm,Complex.ofReal_mul,← mul_assoc,z,add_zero,mul_pow,pow_mul,
      ← Complex.ofReal_pow,Real.sq_sqrt ht.1.le]
    ring
  rw [integral_congr_ae he,← integral_tsum_of_summable_integral_norm hi hs,jSeries,← tsum_mul_left]
  apply tsum_congr
  intro m
  dsimp only [f]
  rw [integral_const_mul,bessel_beta_moment]
  simp only [besselTerm,z,zero_add,add_zero,pow_add]
  have hm : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : ((n+1+m).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

theorem bessel_factorial_bound (h0 : ∀ r : ℝ, 0 < r → ‖jSeries 0 r‖ ≤ 1)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖jSeries n r‖ ≤ (2*π*r)^n / n.factorial := by
  cases n with
  | zero => simpa using h0 r hr
  | succ n =>
    have hi : Integrable (fun t : ℝ => (1-t)^n) μ :=
      (show Continuous (fun t : ℝ => (1-t)^n) by fun_prop).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have he : (∫ t : ℝ in S, (1-t)^n) = (n.factorial:ℝ)/(n+1).factorial := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      simpa only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,add_zero,
        Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
        Complex.ofReal_natCast] using bessel_beta_moment 0 n
    rw [bessel_sonine,norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi ?_) (norm_nonneg _)).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr ht.2) _)
        (h0 _ (mul_pos hr (Real.sqrt_pos.mpr ht.1)))
    rw [he,norm_div,norm_pow,norm_mul,Complex.norm_natCast,Complex.norm_real,
      Real.norm_of_nonneg hr.le,freq,norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp

end QuadraticTwists.Hilbert.Hecke
