import HilbertTTRealInner
import HilbertRealUnitWindowMass

/-! §§26–27, v1 lines 5848–5887 and 6011–6038. Compute the
upper triangular integral for the calibrated measure on both signs.
The diagonal value is the normalization used in the regular cell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Set
open scoped ENNReal
set_option maxHeartbeats 1200000

theorem tt_real_mass_ne {h : ℕ} (hh : 2 ≤ h) : ttRealMass h ≠ 0 := by
  have hn : (↑(2*h-1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : (↑Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hn (mul_ne_zero (by norm_num) hp))
    (by norm_num)) (tt_real_beta_props hh).1

theorem tt_upper_density {h : ℕ} (hh : 2 ≤ h) (z y : ℝ) :
    |y|⁻¹ • realProjector (2*h-1) !![y,z;0,1] =
      (Ioi (0:ℝ)).indicator (fun x : ℝ =>
        ((↑(2*h-1:ℕ):ℂ)/(4*Real.pi) * 2^(2*h)) *
        ((x:ℂ)^(h-1) / (1+I*z+x)^(2*h))) y := by
  have hd : (!![y,z;0,1] : Matrix (Fin 2) (Fin 2) ℝ).det = y := by simp [Matrix.det_fin_two]
  rw [realProjector,hd]
  by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.mpr hy),if_pos hy,abs_of_pos hy,Complex.real_smul,
      ofReal_inv,show 2*h-1+1 = 2*h by omega]
    have he : (-(↑z:ℂ) + 0 + I*((y:ℂ)+1)) = I * (1+I*z+y) := by
      linear_combination -(z:ℂ) * I_sq
    simp only [show (!![y,z;0,1] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = z from rfl,
      show (!![y,z;0,1] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 from rfl,
      show (!![y,z;0,1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = y from rfl,
      show (!![y,z;0,1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 from rfl,ofReal_zero,ofReal_one]
    rw [he,mul_pow I,mul_pow (2:ℂ),pow_mul (↑(Real.sqrt y):ℂ),← ofReal_pow,Real.sq_sqrt hy.le,
      show (y:ℂ)^h = (y:ℂ)^(h-1)*y by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    have hn := ofReal_ne_zero.mpr hy.ne'
    have hi := pow_ne_zero (2*h) I_ne_zero
    have hc (a b c d e f : ℂ) (hd : d ≠ 0) (he : e ≠ 0) :
        e⁻¹ * (a * (b*d) * (c*e) / (d*f)) = a*b*(c/f) := by
      rw [show a * (b*d) * (c*e) = d*(e*(a*b*c)) by ring,mul_div_mul_left _ _ hd,
        mul_div_assoc e,inv_mul_cancel_left₀ he,mul_div_assoc]
    exact hc _ _ _ _ _ _ hi hn
  rw [indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from hy),if_neg hy,smul_zero]

theorem tt_real_upper (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    {h : ℕ} (hh : 2 ≤ h) (z : ℝ) :
    Integrable (fun y : ℝˣ => realProjector (2*h-1) !![y.val,z;0,1]) ρ ∧
    (∫ y : ℝˣ, realProjector (2*h-1) !![y.val,z;0,1] ∂ρ) =
      ttRealMass h / (1+I*z)^h := by
  have hn : 1+I*(z:ℂ) ≠ 0 := fun e => by simpa using congrArg Complex.re e
  have hp : 0 < ((1:ℂ)/(1+I*z)).re := by
    rw [Complex.div_re]
    simp only [one_re,one_im,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,one_mul,zero_div,add_zero]
    have hp := Complex.normSq_pos.mpr hn
    positivity
  have he := (tt_complex_beta hp hh).2
  simp only [one_mul,mul_one] at he
  rw [mixed_real_unit_window_unique ρ hρ]
  suffices e : (∫ y : ℝˣ, realProjector (2*h-1) !![y.val,z;0,1] ∂mixedRealUnitsMeasure) =
      ttRealMass h / (1+I*z)^h from
    ⟨Integrable.of_integral_ne_zero (e.trans_ne (div_ne_zero (tt_real_mass_ne hh) (pow_ne_zero _ hn))),e⟩
  let f := fun y : ℝ => ENNReal.ofReal (|y|⁻¹)
  have hm : Measurable f := by unfold f; fun_prop
  have ht : ∀ᵐ y : ℝ ∂volume, f y < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [← mixed_real_val_embedding.integral_map (μ := mixedRealUnitsMeasure)
    (fun y : ℝ => realProjector (2*h-1) !![y,z;0,1]),mixed_real_units_map,
    integral_withDensity_eq_integral_toReal_smul hm ht]
  simp_rw [show ∀ y : ℝ, (f y).toReal = |y|⁻¹ from fun y =>
    ENNReal.toReal_ofReal (by positivity),tt_upper_density hh]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,he,ttRealMass,mul_div_assoc]

theorem tt_real_diagonal (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    {h : ℕ} (hh : 2 ≤ h) :
    Integrable (fun y : ℝˣ => realProjector (2*h-1) !![y.val,0;0,1]) ρ ∧
    (∫ y : ℝˣ, realProjector (2*h-1) !![y.val,0;0,1] ∂ρ) = ttRealMass h := by
  simpa using tt_real_upper ρ hρ hh 0

end QuadraticTwists.Hilbert.Hecke
