import Manin.UnitaryFrequency
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace Manin

open Complex
open scoped Real

private theorem along_line {K : Type} [Field K] [TopologicalSpace K] [HasContinuousInv₀ K]
    (χ : Kˣ →* ℂ) (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1)
    (u : ℝ → Kˣ) (hu : Continuous fun x => (u x : K)) (hz : (u 0 : K) = 1)
    (hm : ∀ x y, (u (x + y) : K) = (u x : K) * (u y : K)) :
    ∃ t : ℝ, ∀ x : ℝ, χ (u x) = exp ((t * x : ℝ) * I) := by
  have h : Continuous u := Units.isEmbedding_val₀.continuous_iff.mpr hu
  refine unitary_frequency (χ ∘ u) (hc.comp h) (fun _ => hn _) ?_ ?_
  · simp [show u 0 = 1 from Units.ext hz]
  · intro x y
    simp [show u (x + y) = u x * u y from Units.ext (hm x y)]

theorem unitary_real_parameter (χ : ℝˣ →* ℂ) (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ (δ : Bool) (t : ℝ), ∀ x : ℝˣ, χ x =
      (Real.sign (x : ℝ) : ℂ) ^ δ.toNat * ((|(x : ℝ)| : ℝ) : ℂ) ^ (I * t) := by
  let u := fun x : ℝ => Units.mk0 (Real.exp x) (Real.exp_pos x).ne'
  obtain ⟨t, ht⟩ := along_line χ hc hn u Real.continuous_exp Real.exp_zero Real.exp_add
  have hs : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_sq, one_pow, map_one]
  obtain ⟨δ, hδ⟩ : ∃ δ : Bool, χ (-1) = (-1 : ℂ) ^ δ.toNat := by
    rcases sq_eq_one_iff.mp hs with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, by simpa using h⟩
  refine ⟨δ, t, fun x => ?_⟩
  have hp := abs_pos.mpr x.ne_zero
  have he : (u (Real.log |(x : ℝ)|) : ℝ) = |(x : ℝ)| := Real.exp_log hp
  have hv : χ (u (Real.log |(x : ℝ)|)) = ((|(x : ℝ)| : ℝ) : ℂ) ^ (I * t) := by
    rw [ht, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le, ofReal_mul]
    congr 1
    ring
  rw [← hv]
  rcases lt_or_gt_of_ne x.ne_zero with h | h
  · have hx : x = -1 * u (Real.log |(x : ℝ)|) := by
      apply Units.ext
      rw [Units.val_mul, he, abs_of_neg h]
      simp
    rw [Real.sign_of_neg h, ofReal_neg, ofReal_one, ← hδ, ← map_mul, ← hx]
  · have hx : x = u (Real.log |(x : ℝ)|) := Units.ext (he.trans (abs_of_pos h)).symm
    rw [Real.sign_of_pos h, ofReal_one, one_pow, one_mul, ← hx]

theorem unitary_complex_parameter (χ : ℂˣ →* ℂ) (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ (m : ℤ) (t : ℝ), ∀ x : ℂˣ, χ x =
      ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ m * ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (I * t) := by
  let u := fun x : ℝ => Units.mk0 (exp (x * I)) (exp_ne_zero _)
  let v := fun x : ℝ => Units.mk0 (exp (x : ℂ)) (exp_ne_zero _)
  obtain ⟨a, ha⟩ := along_line χ hc hn u (by simp only [u, Units.val_mk0]; fun_prop)
    (by simp [u]) (by intros; simp [u, add_mul, exp_add])
  obtain ⟨b, hb⟩ := along_line χ hc hn v (by simp only [v, Units.val_mk0]; fun_prop)
    (by simp [v]) (by intros; simp [v, exp_add])
  have hperiod : u (2 * π) = 1 := by
    apply Units.ext
    simp [u, exp_two_pi_mul_I]
  have hp := ha (2 * π)
  rw [hperiod, map_one, ofReal_mul, ofReal_mul, ofReal_ofNat] at hp
  obtain ⟨m, hm⟩ := exp_eq_one_iff.mp hp.symm
  rw [mul_assoc] at hm
  have ham := mul_right_cancel₀ (show (2 * (π : ℂ) * I) ≠ 0 from
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) hm
  refine ⟨m, b / 2, fun x => ?_⟩
  let r := ‖(x : ℂ)‖
  have hr : 0 < r := norm_pos_iff.mpr x.ne_zero
  have hv : (v (Real.log r) : ℂ) = r := by
    change exp _ = _
    rw [← ofReal_exp, Real.exp_log hr]
  have hu : (u (arg x) : ℂ) = (x : ℂ) / r := by
    apply (eq_div_iff (ofReal_ne_zero.mpr hr.ne')).mpr
    rw [mul_comm]
    exact norm_mul_exp_arg_mul_I _
  have hx : x = u (arg x) * v (Real.log r) := by
    apply Units.ext
    rw [Units.val_mul, hu, hv, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hr.ne')]
  have harg : χ (u (arg x)) = ((x : ℂ) / r) ^ m := by
    rw [ha, ← hu, ofReal_mul, ham, mul_assoc, exp_int_mul]
    rfl
  have hrad : χ (v (Real.log r)) = ((r ^ 2 : ℝ) : ℂ) ^ (I * (b / 2 : ℝ)) := by
    rw [hb, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (pow_pos hr 2).ne'),
      ← ofReal_log (pow_pos hr 2).le, Real.log_pow, ofReal_mul, ofReal_mul, ofReal_div]
    push_cast
    congr 1
    ring
  exact (congrArg χ hx).trans ((map_mul χ _ _).trans (congrArg₂ (· * ·) harg hrad))

end Manin
