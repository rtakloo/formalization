import QuadraticTwists.SmoothMellin

/-! §21.1. The multiplier of the basic Gaussian Mellin kernel for
a monomial derivative. The majorization is valid on the entire line,
without a cutoff at imaginary part 1. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Arithmetic Arithmetic.MellinBounds Arithmetic.SmoothMellin Finset MeasureTheory

def modifier (T : ℝ) (j : ℕ) (z : ℂ) :=
  (j.factorial:ℂ) * ∑ h ∈ range (j/2+1),
    (-1:ℂ)^h / h.factorial / ((T:ℂ)^j * z^(j-2*h))

def cap (j : ℕ) := (j.factorial:ℝ) * ∑ h ∈ range (j/2+1), 1/(h.factorial:ℝ)

theorem cap_nonneg (j : ℕ) : 0 ≤ cap j := by unfold cap; positivity

theorem minorant {T r : ℝ} (ht : 1 ≤ T) (hr : 1/T ≤ r)
    {j h : ℕ} (hh : 2*h ≤ j) : 1 ≤ T^j * r^(j-2*h) := by
  have hT : 0 < T := by linarith
  have h₁ : 1 ≤ T*r := by rwa [mul_comm,← div_le_iff₀ hT]
  have h₂ := one_le_pow₀ h₁ (n := j-2*h)
  rw [mul_pow] at h₂
  calc
    _ ≤ T^(2*h) * (T^(j-2*h) * r^(j-2*h)) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ht) h₂
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hh]

theorem modifier_bound {T : ℝ} (ht : 1 ≤ T) (j : ℕ) {z : ℂ} (hz : 1/T ≤ ‖z‖) :
    ‖modifier T j z‖ ≤ cap j := by
  rw [modifier,cap,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun h hh => ?_)
  have h' := mem_range.mp hh
  rw [norm_div,norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast,norm_mul,
    norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  exact div_le_self (by positivity) (minorant ht hz (by omega))

theorem modifier_neg (T : ℝ) (j : ℕ) (z : ℂ) :
    modifier T j (-z) = (-1:ℂ)^j * modifier T j z := by
  rw [modifier,modifier,mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have h' := mem_range.mp hh
  have he : (-z)^(j-2*h) = (-1:ℂ)^j*z^(j-2*h) := by
    rw [neg_pow]
    have hp := pow_add (-1:ℂ) (j-2*h) (2*h)
    rw [Nat.sub_add_cancel (by omega),pow_mul] at hp
    norm_num at hp
    rw [hp]
  rw [he]
  have hi : ((-1:ℂ)^j)⁻¹ = (-1:ℂ)^j := by rw [← inv_pow]; simp
  simp only [div_eq_mul_inv,mul_inv_rev,hi]
  ring

def H (T : ℝ) (j : ℕ) (z : ℂ) := modifier T j z * Functional.g z

theorem reflection (T : ℝ) (j : ℕ) (z : ℂ) :
    H T j (-z) = -(-1:ℂ)^j * H T j z := by
  rw [H,H,modifier_neg,Functional.g,Functional.g,neg_sq,mul_neg,div_neg]
  ring

theorem modifier_cont (T : ℝ) (j : ℕ) {a : ℝ} (ha : a ≠ 0) :
    Continuous (fun t => modifier T j (line a t)) := by
  unfold modifier
  apply continuous_const.mul
  apply continuous_finset_sum
  intro h _
  simp only [div_eq_mul_inv,mul_inv_rev]
  have hc : Continuous (line a) := by unfold line; fun_prop
  have hn (t : ℝ) : line a t ≠ 0 := line_ne ha t
  exact continuous_const.mul (((hc.pow _).inv₀ (fun t => pow_ne_zero _ (hn t))).mul continuous_const)

variable (I : Instance) {a T : ℝ}

def twisted (T : ℝ) (j : ℕ) (a : ℝ) (d : ℕ) (u t : ℝ) :=
  modifier T j (line a t) * scaled I a d u t

def vertical (T : ℝ) (j : ℕ) (a : ℝ) (d : ℕ) (u : ℝ) :=
  ∫ t : ℝ, twisted I T j a d u t

def weighted (T : ℝ) (j : ℕ) (a x : ℝ) := (vertical I T j a 0 (Real.log x)).re

theorem line_modifier (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (j : ℕ) (t : ℝ) :
    ‖modifier T j (line a t)‖ ≤ cap j := by
  apply modifier_bound ht
  exact ha.trans (by simpa [line_re] using Complex.abs_re_le_norm (line a t))

theorem line_nonzero (ht : 1 ≤ T) (ha : 1/T ≤ |a|) : a ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (one_div_pos.mpr (by linarith)) ha)

theorem twisted_int (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a) (j d : ℕ) (u : ℝ) :
    Integrable (twisted I T j a d u) := by
  have hn := line_nonzero ht ha
  have hi := scaled_int I hn hp d u
  refine (hi.norm.const_mul (cap j)).mono'
    ((modifier_cont T j hn).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [twisted,norm_mul]
    exact mul_le_mul_of_nonneg_right (line_modifier ht ha j t) (norm_nonneg _)

open Filter Topology
theorem vertical_diff (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a) (j d : ℕ) (u : ℝ) :
    HasDerivAt (vertical I T j a d) (vertical I T j a (d+1) u) u := by
  let B := cap j * Real.exp (-a*u+|a|)
  have h (t v : ℝ) (hv : v ∈ Metric.ball u 1) :
      ‖twisted I T j a (d+1) v t‖ ≤ B * ‖raw I a (d+1) t‖ := by
    rw [twisted,norm_mul,SmoothMellin.scaled_norm,mul_comm ‖raw I a (d+1) t‖,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine mul_le_mul (line_modifier ht ha j t) (Real.exp_le_exp.mpr ?_) (by positivity) (cap_nonneg _)
    rw [Metric.mem_ball,Real.dist_eq] at hv
    have he : -a*(v-u) ≤ |a| := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) hv.le
    linarith only [he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := twisted I T j a d) (F' := twisted I T j a (d+1)) (x₀ := u)
    (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun v => (twisted_int I ht ha hp j d v).aestronglyMeasurable)
    (twisted_int I ht ha hp j d u) (twisted_int I ht ha hp j (d+1) u).aestronglyMeasurable
    (Eventually.of_forall h)
    ((raw_int I (line_nonzero ht ha) hp (d+1)).norm.const_mul B)
    (Eventually.of_forall fun t v _ => (scaled_diff I a d v t).const_mul _)).2

theorem iter_vertical (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a) (j d : ℕ)
    {x : ℝ} (hx : 0 < x) :
    E^[d] (weighted I T j a) x = (vertical I T j a d (Real.log x)).re := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have he : E^[d] (weighted I T j a) =ᶠ[𝓝 x] (fun y => (vertical I T j a d (Real.log y)).re) :=
      (lt_mem_nhds hx).mono fun y hy => ih hy
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Real.log x)
      (vertical_diff I ht ha hp j d (Real.log x))
    have hh : HasDerivAt (fun y => (vertical I T j a d (Real.log y)).re)
        ((vertical I T j a (d+1) (Real.log x)).re * x⁻¹) x := hd.comp x (Real.hasDerivAt_log hx.ne')
    rw [Function.iterate_succ_apply',E,he.deriv_eq,hh.deriv]
    field_simp

theorem vertical_bound (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a)
    (j d : ℕ) (u : ℝ) :
    ‖vertical I T j a d u‖ ≤ cap j * (massAt a d * MellinBounds.envelope I 1 a *
      Real.exp (-a*u)) := by
  have hb : ∀ t : ℝ, ‖twisted I T j a d u t‖ ≤
      (cap j * (cost a * MellinBounds.envelope I 1 a * Real.exp (-a*u))) *
        polynomialMajorant a d t := by
    intro t
    rw [twisted,norm_mul,mul_assoc (cap j)]
    refine mul_le_mul (line_modifier ht ha j t) ?_ (norm_nonneg _) (cap_nonneg _)
    rw [SmoothMellin.scaled_norm,mul_right_comm (cost a * MellinBounds.envelope I 1 a)]
    exact mul_le_mul_of_nonneg_right
      (polynomial_bound I (by decide : 0 < 1) (line_nonzero ht ha) hp d t) (Real.exp_pos _).le
  have he := norm_integral_le_of_norm_le
    ((polynomial_integrable a d).const_mul _) (Eventually.of_forall hb)
  rw [integral_const_mul] at he
  exact he.trans_eq (by unfold massAt; ring)

theorem weighted_bound (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a)
    (j d : ℕ) {x : ℝ} (hx : 0 < x) :
    |E^[d] (weighted I T j a) x| ≤ cap j * (massAt a d * MellinBounds.envelope I 1 a * x^(-a)) := by
  rw [iter_vertical I ht ha hp j d hx,Real.rpow_def_of_pos hx,mul_comm (Real.log x)]
  exact (Complex.abs_re_le_norm _).trans (vertical_bound I ht ha hp j d _)

open Sieve

theorem high_line (ht : 1 ≤ T) (j d : ℕ) {m : ℕ} (mp : 0 < (m:ℝ))
    (hm : (m:ℝ) ≤ ell I) {x : ℝ} (hx : 0 < x) :
    |E^[d] (weighted I T j m) x| ≤ cap j * (upperAt d m * (K I * I.D.q / x)^m) := by
  have ha : 1/T ≤ |(m:ℝ)| := by
    rw [abs_of_pos mp]
    exact ((div_le_one (by linarith : 0 < T)).mpr ht).trans
      (by exact_mod_cast (Nat.cast_pos.mp mp : 0 < m))
  refine (weighted_bound I ht ha (add_pos (ell_pos I) mp) j d hx).trans
    (mul_le_mul_of_nonneg_left ?_ (cap_nonneg _))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (positive_envelope I (by decide : 0 < 1) hm) (massAt_nonneg _ _)) (by positivity)).trans_eq
  rw [Real.rpow_neg hx.le,Real.rpow_natCast,Nat.cast_one,div_one,upperAt,div_pow]
  ring

theorem low_line (ht : 1 ≤ T) (j d : ℕ) {m : ℕ} (mp : 0 < (m:ℝ))
    (hm : 2*(m:ℝ) ≤ ell I) {x : ℝ} (hx : 0 < x) :
    |E^[d] (weighted I T j (-(m:ℝ))) x| ≤ cap j * (lowerAt d m * (x/(K I * I.D.q))^m) := by
  have hp : 0 < ell I + -(m:ℝ) := by linarith
  have ha : 1/T ≤ |-(m:ℝ)| := by
    rw [abs_neg, abs_of_pos mp]
    exact ((div_le_one (by linarith : 0 < T)).mpr ht).trans
      (by exact_mod_cast (Nat.cast_pos.mp mp : 0 < m))
  refine (weighted_bound I ht ha hp j d hx).trans (mul_le_mul_of_nonneg_left ?_ (cap_nonneg _))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (negative_envelope I (by decide : 0 < 1) hm) (massAt_nonneg _ _)) (by positivity)).trans_eq
  rw [neg_neg,Real.rpow_natCast,Nat.cast_one,lowerAt,div_pow,div_pow]
  ring

end QuadraticTwists.DiffTrace
