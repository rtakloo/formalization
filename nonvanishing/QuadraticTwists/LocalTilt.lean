import QuadraticTwists.Finite
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-! # A uniform one-prime estimate for Lemma 10.1

The second-order calculation uses only the first two moments and
the support interval. We retain an absolute cubic remainder for
both signs of the character, every unit phase and every real |h| ≤ 2.
-/
noncomputable section
namespace QuadraticTwists.Typical
open Finset Real

def localSquare (p a : ℝ) (z : ℂ) (x : ℝ) :=
  ‖1 + z * (((2 - p*(a*x))/(p-1):ℝ):ℂ)‖ ^ 2

def tiltConstant := exp 4 * 116 + (exp 4 + 13) * 64 * 13 + 128

theorem tiltConstant_pos : 0 < tiltConstant := by unfold tiltConstant; positivity

namespace Tilt

variable {p a u v x b h r L Q : ℝ}

theorem prod_abs {A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem sum_abs {A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a+b| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem exp_cubic (hu : |u| ≤ 4) :
    |exp u - (1+u+u^2/2)| ≤ (exp 4 + 13) * |u|^3 := by
  by_cases hh : |u| ≤ 1
  · have hx := Real.exp_bound hh (show 0 < 3 by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    apply hx.trans
    have : 0 ≤ exp 4 * |u|^3 := by positivity
    linarith [show 0 ≤ |u|^3 by positivity]
  · have he : |exp u| ≤ exp 4 := by
      rw [abs_of_pos (exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans hu)
    have hq : |u^2/2| ≤ 8 := by
      rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [pow_le_pow_left₀ (abs_nonneg _) hu 2]
    refine (abs_sub _ _).trans ?_
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ exp 4+13)
      (one_le_pow₀ (le_of_not_ge hh) : 1 ≤ |u|^3))
    linarith [sum_abs (sum_abs (show |(1:ℝ)| ≤ 1 by simp) hu) hq]

theorem unit_square {z : ℂ} (hz : ‖z‖ = 1) (y : ℝ) :
    ‖1 + z * (y:ℂ)‖^2 = 1 + 2 * z.re * y + y^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq (z * _),
    norm_mul,hz,Complex.norm_real,Real.norm_eq_abs,one_mul,sq_abs]
  simp
  ring

theorem size (hp : 2 ≤ p) (ha : a^2 = 1/p) : |a| ≤ 1 := by
  have h : 1/p ≤ 1 := (div_le_one (by linarith : 0 < p)).mpr (by linarith)
  nlinarith [sq_abs a]

theorem fraction (hp : 2 ≤ p) (ha : a^2 = 1/p) (hx : |x| ≤ 2) :
    ∃ v : ℝ, |v| ≤ 8 ∧ (2 - p*(a*x))/(p-1) = a*v ∧ v+x = a*(2+a*v) := by
  have hd : 0 < p-1 := by linarith
  have hp' : 0 < p := by linarith
  have h : p*a^2 = 1 := by rw [ha,mul_one_div,div_self hp'.ne']
  refine ⟨p/(p-1) * (2*a-x),?_,?_,?_⟩
  · have hu : |p/(p-1)| ≤ 2 := by
      rw [abs_of_pos (div_pos hp' hd),div_le_iff₀ hd]; linarith
    have hw : |2*a-x| ≤ 4 := by
      rw [sub_eq_add_neg]
      have hm := sum_abs (prod_abs (show |(2:ℝ)| ≤ 2 by norm_num) (size hp ha))
        (show |-x| ≤ 2 by rwa [abs_neg])
      exact hm.trans (by norm_num)
    exact (prod_abs hu hw).trans (by norm_num)
  · field_simp
    linear_combination -2*h
  · field_simp
    linear_combination (x-2*a)*h

theorem cubic_square (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hx : |x| ≤ 2) (hv : |v| ≤ 8)
    (he : v+x = a*(2+a*v)) :
    |1 + 2*b*(a*v) + (a*v)^2 - (1+a*(-2*b*x)+a^2*(4*b+x^2))| ≤ 116 * |a|^3 := by
  have h₂ : |(2:ℝ)| ≤ 2 := by norm_num
  have h := sum_abs (prod_abs (prod_abs h₂ hb) hv)
    (prod_abs (sum_abs h₂ (prod_abs ha hv)) (sum_abs hv (show |-x| ≤ 2 by rwa [abs_neg])))
  have hk : |2*b*v + (2+a*v)*(v-x)| ≤ 116 := by
    rw [sub_eq_add_neg]
    exact h.trans (by norm_num)
  rw [show 1 + 2*b*(a*v) + (a*v)^2 - (1+a*(-2*b*x)+a^2*(4*b+x^2)) =
      (2*b*v + (2+a*v)*(v-x)) * a^3 by
    linear_combination (2*b*a+a^2*(v-x))*he,
    abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem polynomial (ha : |a| ≤ 1) (hu : |u| ≤ 4) (hl : |L| ≤ 4) (hq : |Q| ≤ 8) :
    |(1+a*u+(a*u)^2/2)*(1+a*L+a^2*Q) -
      (1+a*(u+L)+a^2*(u^2/2+u*L+Q))| ≤ 128*|a|^3 := by
  have h₂ : |u^2/2| ≤ 8 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hu 2]
  have hk : |u^2/2 * L + (u+a*(u^2/2))*Q| ≤ 128 :=
    (sum_abs (prod_abs h₂ hl) (prod_abs (sum_abs hu (prod_abs ha h₂)) hq)).trans (by norm_num)
  rw [show (1+a*u+(a*u)^2/2)*(1+a*L+a^2*Q) - (1+a*(u+L)+a^2*(u^2/2+u*L+Q)) =
    (u^2/2 * L + (u+a*(u^2/2))*Q)*a^3 by ring,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem product (ha : |a| ≤ 1) (hu : |u| ≤ 4) (hl : |L| ≤ 4) (hq : |Q| ≤ 8)
    (hr : |r - (1+a*L+a^2*Q)| ≤ 116 * |a|^3) :
    |exp (a*u) * r - (1+a*(u+L)+a^2*(u^2/2+u*L+Q))| ≤ tiltConstant * |a|^3 := by
  have hy : |a*u| ≤ 4 := by simpa only [one_mul] using prod_abs ha hu
  have hy' : |exp (a*u)| ≤ exp 4 := by
    rw [abs_of_pos (exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hy)
  have he := exp_cubic hy
  rw [abs_mul,mul_pow |a|] at he
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 3)
      (by positivity : 0 ≤ |a|^3)) (by positivity : 0 ≤ exp 4 + 13)
  have hq' : |1+a*L+a^2*Q| ≤ 13 := by
    have h₂ : |a^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
    exact (sum_abs (sum_abs (show |(1:ℝ)| ≤ 1 by simp) (prod_abs ha hl))
      (prod_abs h₂ hq)).trans (by norm_num)
  have h := sum_abs (sum_abs (prod_abs hy' hr) (prod_abs (he.trans hm) hq'))
    (polynomial ha hu hl hq)
  unfold tiltConstant
  convert h using 1
  · congr 1
    ring
  · ring

/-- The linear and quadratic terms are kept separate for averaging. -/
def quadratic (a b h x : ℝ) :=
  1 + 4*a^2*b + a*(h-2*b)*x + a^2*(h^2/2-2*h*b+1)*x^2

theorem pointwise {z : ℂ} (hp : 2 ≤ p) (ha : a^2 = 1/p) (hz : ‖z‖ = 1)
    (hh : |h| ≤ 2) (hx : |x| ≤ 2) :
    |exp (h*(a*x))*localSquare p a z x - quadratic a z.re h x| ≤
      tiltConstant * |a|^3 := by
  have hb : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
  obtain ⟨v,hv,hf,he⟩ := fraction hp ha hx
  have h₀ := size hp ha
  have hl : |-2*z.re*x| ≤ 4 :=
    (prod_abs (prod_abs (show |(-2:ℝ)| ≤ 2 by norm_num) hb) hx).trans (by norm_num)
  have hq : |4*z.re+x^2| ≤ 8 := by
    have h₂ : |x^2| ≤ 4 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans (by norm_num)
    exact (sum_abs (prod_abs (show |(4:ℝ)| ≤ 4 by norm_num) hb) h₂).trans (by norm_num)
  have hu : |h*x| ≤ 4 := (prod_abs hh hx).trans (by norm_num)
  rw [localSquare,unit_square hz,hf,mul_left_comm h a x]
  apply le_trans _ (product h₀ hu hl hq (cubic_square h₀ hb hx hv he))
  unfold quadratic
  apply le_of_eq
  congr 2
  ring

theorem cubic_scale (hp : 2 ≤ p) (ha : a^2 = 1/p) :
    |a|^3 = 1/(p^(3/2:ℝ)) := by
  have h : 0 < p := by linarith
  calc
    _ = (|a|^2)^(3/2:ℝ) := by
      rw [← Real.rpow_natCast_mul (abs_nonneg _),
        show (↑(2:ℕ):ℝ)*(3/2:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    _ = _ := by rw [sq_abs,ha,Real.div_rpow zero_le_one h.le,Real.one_rpow]

variable {n : ℕ} (μ : Law n) (t : Fin n → ℝ)

theorem avg_quadratic (ht : μ.avg t = 0) (ht₂ : μ.avg (fun i => (t i)^2) = 1)
    (ha : a^2 = 1/p) (b h : ℝ) :
    μ.avg (fun i => quadratic a b h (t i)) = 1+(1+h^2/2+(4-2*h)*b)/p := by
  calc
    _ = (1+4*a^2*b)*(∑ i, μ.w i) + a*(h-2*b)*μ.avg t +
        a^2*(h^2/2-2*h*b+1)*μ.avg (fun i => (t i)^2) := by
      simp only [Law.avg,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold quadratic; ring
    _ = _ := by rw [μ.total,ht,ht₂,ha]; ring

end Tilt

/-- The integral in Lemma 10.1 for every finite law with the stated
moments. The error is absolute, uniform in all the displayed data. -/
theorem local_estimate {n : ℕ} (μ : Law n) (t : Fin n → ℝ)
    (ht : ∀ i, |t i| ≤ 2) (h₁ : μ.avg t = 0) (h₂ : μ.avg (fun i => (t i)^2) = 1)
    (p a : ℝ) (z : ℂ) (h : ℝ) (hp : 2 ≤ p) (ha : a^2 = 1/p) (hz : ‖z‖ = 1) (hh : |h| ≤ 2) :
    |μ.avg (fun i => exp (h*(a*t i)) * localSquare p a z (t i)) -
      (1 + (1+h^2/2+(4-2*h)*z.re)/p)| ≤ tiltConstant * (1/(p^(3/2:ℝ))) := by
  rw [← Tilt.avg_quadratic μ t h₁ h₂ ha,← Tilt.cubic_scale hp ha,
    Law.avg,Law.avg,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, μ.w i * (tiltConstant * |a|^3) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (μ.nonneg i)]
      exact mul_le_mul_of_nonneg_left (Tilt.pointwise hp ha hz hh (ht i)) (μ.nonneg i)
    _ = _ := by rw [← sum_mul,μ.total,one_mul]

theorem local_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (μ : Law n) (t : Fin n → ℝ),
    (∀ i, |t i| ≤ 2) → μ.avg t = 0 → μ.avg (fun i => (t i)^2) = 1 →
    ∀ (p a : ℝ) (z : ℂ) (h : ℝ), 2 ≤ p → a^2 = 1/p → ‖z‖ = 1 → |h| ≤ 2 →
    μ.avg (fun i => exp (h*(a*t i)) * localSquare p a z (t i)) ≤
      1 + (1+h^2/2+(4-2*h)*z.re)/p + C*(1/(p^(3/2:ℝ))) := by
  refine ⟨tiltConstant,tiltConstant_pos.le,?_⟩
  intro n μ t ht h₁ h₂ p a z h hp ha hz hh
  exact sub_le_iff_le_add'.mp
    (le_trans (le_abs_self _) (local_estimate μ t ht h₁ h₂ p a z h hp ha hz hh))

end QuadraticTwists.Typical
