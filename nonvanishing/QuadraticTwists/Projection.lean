import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projection constants for quadratic twists

Exact estimates used in §§14–15 of R. Takloo-Bighash, *Quadratic twists of
modular and Hilbert modular forms in a single weight*. All terminating
decimals below denote rationals in ℝ. No estimated logarithm is an input.
This module also treats the local bilinear identities in §§10–12 and
the derivative bounds for the progression in §3.
-/

noncomputable section

namespace QuadraticTwists.Projection

/-- The length exponent used in §15. -/
def θ : ℝ := 3333 / 10000

/-- The extra rectangle in the semiprime projection. -/
def c₃ : ℝ :=
  1 / 8 - 13 / 32 * Real.log (4 / 3) - 9 / 32 * Real.log 2 +
    Real.log 2 * Real.log (4 / 3)

/-- The explicit projection variance in §14. -/
def c : ℝ :=
  (1 - 1 / 10000) / 2 + Real.log (3 / 2) +
    ((Real.log 2) ^ 2 - 5 / 4 * Real.log 2 + 1 / 2) / 2 +
    (1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2) + c₃

/-- The part of the bound (15.2) independent of the error term. -/
def small (p : ℝ) : ℝ :=
  2 * Real.sqrt p + 2.52 * p ^ (1 / 4 : ℝ) + 4.58 * p ^ (1 / 6 : ℝ)

theorem length_margins :
    1 / 3 - θ = 1 / 30000 ∧ 1 - 3 * θ = 1 / 10000 ∧
    2 - 6 * θ = 1 / 5000 := by
  norm_num [θ]

theorem log_two_bounds : 0.69314 < Real.log 2 ∧ Real.log 2 < 0.69315 := by
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Expand at x = 1/3 using the remainder in Mathlib's Taylor estimate
for log(1-x). The identity log(2/3) = -log(3/2) fixes the sign. -/
theorem log_three_halves_bounds :
    0.40546 < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.40547 := by
  have ha : |(1 : ℝ) / 3| = 1 / 3 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by rw [ha]; norm_num) 13
  rw [ha] at h
  rw [show (1 : ℝ) - 1 / 3 = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith only [h₁, h₂]

theorem log_four_thirds_bounds :
    0.28767 < Real.log (4 / 3) ∧ Real.log (4 / 3) < 0.28769 := by
  rw [show (4 : ℝ) / 3 = 2 / (3 / 2) by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_three_halves_bounds
  constructor <;> linarith

theorem c₃_bounds : 0.0125 < c₃ ∧ c₃ < 0.0127 := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_four_thirds_bounds
  have lo := mul_le_mul a.le d.le (by norm_num) (by linarith)
  have hi := mul_le_mul b.le e.le (by linarith) (by norm_num)
  unfold c₃
  constructor <;> linarith

theorem c_bounds : 1.025 < c ∧ c < 1.027 := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_three_halves_bounds
  obtain ⟨f, g⟩ := c₃_bounds
  have lo := pow_le_pow_left₀ (by norm_num) a.le 2
  have hi := pow_le_pow_left₀ (by linarith) b.le 2
  unfold c
  constructor <;> linarith

theorem residual_sq : 0 < 2 / θ - 2 * c ∧ 2 / θ - 2 * c < (2 - 0.012)^2 := by
  obtain ⟨a, b⟩ := c_bounds
  unfold θ
  constructor <;> linarith

theorem residual_gap : 0.012 < 2 - Real.sqrt (2 / θ - 2 * c) := by
  have h := (Real.sqrt_lt residual_sq.1.le (by norm_num : (0 : ℝ) ≤ 2 - 0.012)).2
    residual_sq.2
  linarith

theorem fourth_root_bound {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1 / 10^16) :
    p ^ (1 / 4 : ℝ) ≤ 0.0001 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num)
    (show (4 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hp]
  norm_num
  linarith

theorem sixth_root_bound {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1 / 10^16) :
    p ^ (1 / 6 : ℝ) ≤ 0.00216 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num)
    (show (6 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hp]
  norm_num
  linarith

theorem small_lt {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1 / 10^16) :
    small p < 0.011 := by
  have h2 : Real.sqrt p ≤ 0.00000001 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, hl.trans (by norm_num)⟩
  have h4 := fourth_root_bound hp hl
  have h6 := sixth_root_bound hp hl
  unfold small
  linarith

/-- The numerical contradiction in §15 with slack for the asymptotic errors. -/
theorem projection_separation {p : ℝ} (hp : 0 ≤ p)
    (he : 2 - Real.sqrt (2 / θ - 2 * c) ≤ small p + 0.001) :
    1 / 10^16 < p := by
  by_contra! hl
  linarith only [he, small_lt hp hl, residual_gap]

/-! ## Fourth and third norm estimates in the proof of Lemma 14.1 -/

/-- The constants in the norm estimates before rounding. -/
def primeCost := (3 : ℝ) ^ (1 / 4 : ℝ) *
  Real.sqrt ((1 - 1 / 10000) / 2 + Real.log (3 / 2))

def firstCost := (15 : ℝ) ^ (1 / 3 : ℝ) *
  Real.sqrt ((Real.log 2 / 4 - 1 / 8) * Real.log 2)

def diagonalCost := 2 - 2 * Real.log 2

def secondCost := (10395 : ℝ) ^ (1 / 12 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) *
  Real.sqrt ((1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2))

def thirdCost := (15 : ℝ) ^ (1 / 3 : ℝ) * (1 / 2 : ℝ) *
  Real.sqrt (Real.log 2 * Real.log (4 / 3))

private theorem pow_root {a : ℝ} (ha : 0 ≤ a) (n m : ℕ) (hn : n ≠ 0) :
    (a ^ (1 / (n : ℝ))) ^ (n * m) = a ^ m := by
  rw [pow_mul, one_div, Real.rpow_inv_natCast_pow ha hn]

private theorem pow_sqrt {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt a ^ (2 * n) = a ^ n := by
  rw [pow_mul, Real.sq_sqrt ha]

theorem primeCost_lt : primeCost < 1.26 := by
  obtain ⟨a, b⟩ := log_three_halves_bounds
  have nonneg : 0 ≤ (1 - 1 / 10000) / 2 + Real.log (3 / 2) := by linarith
  unfold primeCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (4 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, show ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 ^ 1 from
         pow_root (by norm_num) 4 1 (by decide),
       show Real.sqrt _ ^ 4 = _ from pow_sqrt nonneg 2]
  have hi := pow_le_pow_left₀ nonneg (add_le_add_left b.le _) 2
  linarith

theorem firstCost_lt : firstCost < 0.46 := by
  obtain ⟨a, b⟩ := log_two_bounds
  have lo : 0 ≤ Real.log 2 / 4 - 1 / 8 := by linarith
  have hi : Real.log 2 / 4 - 1 / 8 ≤ 0.69315 / 4 - 1 / 8 := by linarith
  have nonneg := mul_nonneg lo (by linarith : 0 ≤ Real.log 2)
  have cmp := mul_le_mul hi b.le (by linarith) (by norm_num)
  unfold firstCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (6 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, show ((15 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = 15 ^ 2 from
        pow_root (by norm_num) 3 2 (by decide),
      show Real.sqrt _ ^ 6 = _ from pow_sqrt nonneg 3]
  linarith only [pow_le_pow_left₀ nonneg cmp 3]

theorem diagonalCost_lt : diagonalCost < 0.62 := by
  unfold diagonalCost
  linarith only [log_two_bounds.1]

theorem secondCost_lt : secondCost < 0.65 := by
  obtain ⟨a, b⟩ := log_three_halves_bounds
  have nonneg : 0 ≤ (1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2) := by linarith
  have hi := mul_le_mul_of_nonneg_left b.le
    (by norm_num : (0 : ℝ) ≤ (1 / 4 - 1 / 10000) / 2)
  unfold secondCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (12 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, mul_pow, show ((10395 : ℝ) ^ (1 / 12 : ℝ)) ^ 12 = 10395 ^ 1 from
        pow_root (by norm_num) 12 1 (by decide),
      show ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 12 = 3 ^ 3 from
        pow_root (by norm_num) 4 3 (by decide),
      show Real.sqrt _ ^ 12 = _ from pow_sqrt nonneg 6]
  linarith only [pow_le_pow_left₀ nonneg hi 6]

theorem thirdCost_lt : thirdCost < 0.56 := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_four_thirds_bounds
  have nonneg := mul_nonneg (by linarith : 0 ≤ Real.log 2)
    (by linarith : 0 ≤ Real.log (4 / 3))
  have cmp := mul_le_mul b.le e.le (by linarith) (by norm_num)
  unfold thirdCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (6 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, mul_pow, show ((15 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = 15 ^ 2 from
        pow_root (by norm_num) 3 2 (by decide),
      show Real.sqrt _ ^ 6 = _ from pow_sqrt nonneg 3]
  linarith only [pow_le_pow_left₀ nonneg cmp 3]

theorem semiprimeCost_lt : firstCost + diagonalCost + secondCost + thirdCost < 2.29 := by
  linarith only [firstCost_lt, diagonalCost_lt, secondCost_lt, thirdCost_lt]

theorem totalCost_lt :
    2 + 2 * (primeCost + firstCost + diagonalCost + secondCost + thirdCost) < 10 := by
  linarith only [primeCost_lt, semiprimeCost_lt]

/-! ## Evaluation of the four integral contributions in §14 -/

open Set intervalIntegral
open MeasureTheory (volume)

/-- Coefficient detected by a prime. -/
def b₁ (t : ℝ) : ℝ := min t 1

/-- Coefficient detected by a product of distinct primes. -/
def b₂ (t u : ℝ) : ℝ :=
  1 - max (1 - t) 0 - max (1 - u) 0 + max (1 - t - u) 0

theorem b₂_overlap {t u : ℝ} (ht : t ≤ 1) (hu : u ≤ 1) (h : 1 ≤ t + u) :
    b₂ t u = t + u - 1 := by
  unfold b₂
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem b₂_separated {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 1 ≤ u) :
    b₂ t u = t := by
  unfold b₂
  rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma pos_of_interval {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ uIcc a b) :
    0 < x := lt_of_lt_of_le (lt_min ha hb) hx.1

private lemma integrate_linear_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B C : ℝ) :
    (∫ x in a..b, A * x + B + C * x⁻¹) =
    A * ((b^2 - a^2) / 2) + (b - a) * B + C * Real.log (b / a) := by
  have hid : IntervalIntegrable (fun x : ℝ => A * x) volume a b :=
    intervalIntegrable_id.const_mul A
  have hconst : IntervalIntegrable (fun _ : ℝ => B) volume a b :=
    intervalIntegrable_const B
  have hinv : IntervalIntegrable (fun x : ℝ => C * x⁻¹) volume a b := by
    apply IntervalIntegrable.const_mul
    exact intervalIntegrable_inv (f := fun x => x)
      (fun _ hx => (pos_of_interval ha hb hx).ne') continuousOn_id
  rw [intervalIntegral.integral_add (hid.add hconst) hinv,
    intervalIntegral.integral_add hid hconst, integral_const_mul, integral_id,
    integral_const, smul_eq_mul, integral_const_mul, integral_inv_of_pos ha hb]

private lemma inner_integral {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (∫ u in a..b, (t + u - 1)^2 / (t*u)) =
    t⁻¹ * ((b^2 - a^2) / 2) + (b-a) * (2 - 2*t⁻¹) +
    (t - 2 + t⁻¹) * Real.log (b / a) := by
  rw [← integrate_linear_inv ha hb t⁻¹ (2 - 2*t⁻¹) (t - 2 + t⁻¹)]
  refine integral_congr ?_
  intro u hu
  have un := (pos_of_interval ha hb hu).ne'
  dsimp
  field_simp [ht.ne', un]
  ring

theorem third_region :
    (∫ t in (1/4 : ℝ)..(1/2), ∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) = c₃ := by
  let L := Real.log (4/3)
  have h (t : ℝ) (ht : t ∈ uIcc (1/4 : ℝ) (1/2)) :
      (∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) =
        L * t + (1/2 - 2*L) + (L - 9/32)*t⁻¹ := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)] at ht
    obtain ⟨ht₁, ht₂⟩ := ht
    have heq : (∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) =
        ∫ u in (3/4 : ℝ)..1, (t + u - 1)^2 / (t*u) := by
      refine integral_congr ?_
      intro u hu
      rw [uIcc_of_le (by norm_num : (3 : ℝ) / 4 ≤ 1)] at hu
      obtain ⟨hu₁, hu₂⟩ := hu
      dsimp
      rw [b₂_overlap (by linarith) hu₂ (by linarith)]
    rw [heq, inner_integral (by norm_num) (by norm_num) (by linarith),
      show (1 : ℝ) / (3 / 4) = 4 / 3 by norm_num]
    dsimp [L]
    ring
  rw [intervalIntegral.integral_congr (show EqOn _ _ _ from h),
    integrate_linear_inv (by norm_num) (by norm_num)]
  rw [show ((1 : ℝ) / 2) / (1 / 4) = 2 by norm_num]
  unfold c₃
  dsimp [L]
  ring

theorem second_region :
    (∫ t in (1/100 : ℝ)..(1/2), ∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) =
    (1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2) := by
  have h (t : ℝ) (ht : t ∈ uIcc (1/100 : ℝ) (1/2)) :
      (∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) = t * Real.log (3/2) := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 100 ≤ 1 / 2)] at ht
    obtain ⟨ht₁, ht₂⟩ := ht
    have heq : (∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) =
        ∫ u in (1 : ℝ)..(3/2), t * u⁻¹ := by
      refine integral_congr ?_
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)] at hu
      obtain ⟨hu₁, hu₂⟩ := hu
      dsimp
      rw [b₂_separated (by linarith) (by linarith) hu₁]
      field_simp [show t ≠ 0 by linarith, show u ≠ 0 by linarith]
      ring
    rw [heq, integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num), div_one]
  rw [integral_congr (show EqOn _ _ _ from h), integral_mul_const, integral_id]
  ring

theorem prime_region :
    (∫ t in (1/100 : ℝ)..(3/2), b₁ t ^ 2 / t) =
    (1 - 1 / 10000) / 2 + Real.log (3 / 2) := by
  have hlo : EqOn (fun x : ℝ => b₁ x ^ 2 / x) (fun x => x) (uIcc (1/100) 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 : ℝ)/100 ≤ 1)] at hx
    dsimp [b₁]
    rw [min_eq_left hx.2]
    field_simp [show x ≠ 0 by linarith [hx.1]]
    ring
  have hhi : EqOn (fun x : ℝ => b₁ x ^ 2 / x) (fun x => x⁻¹) (uIcc 1 (3/2)) := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3/2)] at hx
    simp [b₁, min_eq_right hx.1]
  have il : IntervalIntegrable (fun x : ℝ => b₁ x ^ 2 / x) volume (1/100) 1 :=
    (continuousOn_id.congr hlo).intervalIntegrable
  have ir : IntervalIntegrable (fun x : ℝ => b₁ x ^ 2 / x) volume 1 (3/2) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.congr ?_ hhi)
    exact continuousOn_id.inv₀ (fun _ hx =>
      (pos_of_interval (by norm_num) (by norm_num) hx).ne')
  rw [← integral_add_adjacent_intervals il ir, integral_congr hlo, integral_congr hhi,
    integral_id, integral_inv_of_pos (by norm_num) (by norm_num), div_one]
  ring

private def triangleKernel (t : ℝ) : ℝ :=
  t⁻¹ * ((1 - t^2) / 2) + (1 - t) * (2 - 2*t⁻¹) +
    (t - 2 + t⁻¹) * (-Real.log t)

private def trianglePrimitive (t : ℝ) : ℝ :=
  (1 - t^2) / 2 * Real.log t - (1-t)^2 - 2 * (1-t) * Real.log t -
    (Real.log t)^2 / 2

private theorem triangle_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt trianglePrimitive (triangleKernel t) t := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hm := hx.const_sub 1
  have hl := Real.hasDerivAt_log ht.ne'
  have hc := (((((hx.pow 2).const_sub 1).div_const 2).mul hl).sub (hm.pow 2)).sub
    ((hm.const_mul 2).mul hl)
  convert hc.sub ((hl.pow 2).div_const 2) using 1
  dsimp [triangleKernel]
  ring

theorem first_region :
    (∫ t in (1/2 : ℝ)..1, ∫ u in t..1, b₂ t u ^ 2 / (t*u)) =
    ((Real.log 2)^2 - 5 / 4 * Real.log 2 + 1 / 2) / 2 := by
  have h (t : ℝ) (ht : t ∈ uIcc (1/2 : ℝ) 1) :
      (∫ u in t..1, b₂ t u ^ 2 / (t*u)) = triangleKernel t := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht
    obtain ⟨ht₁, ht₂⟩ := ht
    have heq : (∫ u in t..1, b₂ t u ^ 2 / (t*u)) =
        ∫ u in t..1, (t + u - 1)^2 / (t*u) := by
      refine integral_congr ?_
      intro u hu
      rw [uIcc_of_le ht₂] at hu
      obtain ⟨hu₁, hu₂⟩ := hu
      dsimp
      rw [b₂_overlap ht₂ hu₂ (by linarith)]
    rw [heq, inner_integral (by linarith) (by norm_num) (by linarith), one_div,
      Real.log_inv, one_pow]
    rfl
  have hc : ContinuousOn triangleKernel (uIcc (1/2 : ℝ) 1) := by
    intro x hx
    have hx' := (pos_of_interval (by norm_num) (by norm_num) hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold triangleKernel
    fun_prop (disch := exact hx')
  rw [integral_congr (show EqOn _ _ _ from h),
    integral_eq_sub_of_hasDerivAt (fun x hx =>
      triangle_deriv (pos_of_interval (by norm_num) (by norm_num) hx)) hc.intervalIntegrable]
  unfold trianglePrimitive
  rw [Real.log_one, one_div (2 : ℝ), Real.log_inv]
  ring

/-- Eq. (14.7), with all three semiprime regions as iterated interval integrals. -/
theorem projection_integral :
    (∫ t in (1/100 : ℝ)..(3/2), b₁ t ^ 2 / t) +
    (∫ t in (1/2 : ℝ)..1, ∫ u in t..1, b₂ t u ^ 2 / (t*u)) +
    (∫ t in (1/100 : ℝ)..(1/2), ∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) +
    (∫ t in (1/4 : ℝ)..(1/2), ∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) = c := by
  rw [prime_region, first_region, second_region, third_region]
  rfl

/-! ## The local squarefree change of basis in §§10 and 12 -/

/-- Apply the inverse of Vₚ to both arguments of Aₚ. The scalar bilinear
formulation also proves the mixed matrix entries by polarization. -/
theorem ordinary_change_basis (p x y u v : ℝ) (hp : 1 < p) :
    (x - 2 / p * y) * (u - 2 / p * v) +
      2 / p * ((x - 2 / p * y) * v + (u - 2 / p * v) * y) +
      (p + 3) / p ^ 2 * y * v =
    x * u + (p - 1) / p ^ 2 * y * v := by
  field_simp [show p ≠ 0 by linarith]
  ring

/-- Apply the same inverse to the logarithmic form Dₚ. -/
theorem logarithmic_change_basis (p x y u v : ℝ) (hp : 1 < p) :
    1 / p * ((x - 2 / p * y) * v + (u - 2 / p * v) * y) +
      3 / p ^ 2 * y * v =
    1 / p * (x * v + u * y) - y * v / p ^ 2 := by
  field_simp [show p ≠ 0 by linarith]
  ring

/-- The minus sign in the logarithmic main term reverses the sign of
the diagonalized logarithmic form. -/
theorem signed_log_contribution (p z : ℝ) (hp : 1 < p) :
    -(2 / p * z * (-p * z / (p-1)) - (-p * z / (p-1)) ^ 2 / p ^ 2) =
      (2 / (p-1) + 1 / (p-1)^2) * z ^ 2 := by
  field_simp [show p ≠ 0 by linarith, show p-1 ≠ 0 by linarith]
  ring

/-- Eq. (12.1) with a permitted to vanish, as required in §20.5.
Use a = 0 at a ramified place and a = ±1/√p at an unramified one. -/
theorem density_cancellation (a t : ℝ) (ha : a^2 < 1) :
    1 + (2 * a^2 - a*t) / (1-a^2) =
      (1-a^2)⁻¹ * (1-a*t+a^2) := by
  field_simp [show 1-a^2 ≠ 0 by linarith]
  ring

/-- Local comparison of mixed and ordinary densities in §20.5.
In particular the inequality holds when exactly one argument vanishes. -/
theorem density_ratio_ge_one (a b : ℝ) (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) :
    1 ≤ (1 - a*b) / Real.sqrt ((1-a^2) * (1-b^2)) := by
  have hp : 0 < (1-a^2) * (1-b^2) := mul_pos (by linarith) (by linarith)
  rw [le_div_iff₀ (Real.sqrt_pos.2 hp), one_mul, Real.sqrt_le_iff]
  constructor <;> nlinarith only [ha, hb, sq_nonneg (a - b)]

/-- Evaluation of the two linear choices and their product at an unramified
prime. Here a and b are the two signed reciprocal square roots of p. -/
theorem mixed_local_values (a b p : ℝ)
    (ha : p * a^2 = 1) (hb : p * b^2 = 1) :
    (2 - a*p*(a+b)) / (p-1) = (1 - a*b*p) / (p-1) ∧
    (2 - b*p*(a+b)) / (p-1) = (1 - a*b*p) / (p-1) ∧
    (4 - 2*p*(a+b)*(a+b) + a*b*p^2*(1 + a^2 + a*b + b^2)) / (p-1)^2 =
      ((p-2)*(a*b*p) + 1) / (p-1)^2 := by
  have he : (a*b*p)^2 = 1 := by
    calc (a*b*p)^2 = (p*a^2) * (p*b^2) := by ring
         _ = 1 := by rw [ha, hb, mul_one]
  have h₁ := congrArg (fun x => a*b*p*x) ha
  have h₂ := congrArg (fun x => a*b*p*x) hb
  dsimp only at h₁ h₂
  refine ⟨?_, ?_, ?_⟩ <;> apply congrArg (fun x : ℝ => x / _) <;>
    linarith only [ha, hb, he, h₁, h₂]

/-- The Euler factor at s=w=0 from the four choices in §12. -/
theorem sum_local_values (p e : ℝ) (hp : 1 < p) :
    1 + 2 * ((1-e) / (p-1)) + ((p-2)*e+1) / (p-1)^2 =
      (1-e/p)/(1-1/p)^2 := by
  have hn : p ≠ 0 := by linarith
  rw [show (1 : ℝ)-1/p = (p-1)/p by field_simp]
  field_simp [hn, show p-1 ≠ 0 by linarith]
  ring

/-! ## The phase derivative in §3

The arctangent form allows the two derivatives to be taken separately
and the cancellation to be carried out over the reals.
-/

def phase (x y : ℝ) : ℝ :=
  Real.arctan (x ^ (1/2 : ℝ) / y ^ (1/2 : ℝ))

theorem phase_eq {x y : ℝ} (hx : 0 < x) :
    phase x y = Real.arctan (Real.sqrt (x / y)) := by
  rw [Real.sqrt_div hx.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rfl

/-- The derivative along a line of constant sum. -/
def phaseDifference (x y : ℝ) :=
  deriv (fun z => phase z y) x - deriv (phase x) y

private theorem root_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ => z ^ (1/2 : ℝ)) (1 / (2 * x ^ (1/2 : ℝ))) x := by
  have h := Real.hasDerivAt_rpow_const (p := (1/2 : ℝ)) (.inl hx.ne')
  rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num, Real.rpow_neg hx.le] at h
  convert h using 1
  ring

theorem phase_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phaseDifference x y = 1 / (2 * Real.sqrt (x*y)) := by
  have ax : 0 < x ^ (1/2 : ℝ) := by positivity
  have ay : 0 < y ^ (1/2 : ℝ) := by positivity
  have hd := ((root_deriv hx).div_const (y ^ (1/2 : ℝ))).arctan
  have he := ((hasDerivAt_const y (x ^ (1/2 : ℝ))).div (root_deriv hy) ay.ne').arctan
  unfold phaseDifference phase
  rw [hd.deriv, he.deriv, Real.sqrt_mul hx.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  generalize x ^ (1/2 : ℝ) = a at ax ⊢
  generalize y ^ (1/2 : ℝ) = b at ay ⊢
  have hab : 0 < b ^ 2 + a ^ 2 := by positivity
  field_simp
  ring

private theorem phase_difference_pow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phaseDifference x y = (1/2 : ℝ) * x ^ (-(1/2) : ℝ) * y ^ (-(1/2) : ℝ) := by
  rw [phase_difference hx hy, Real.sqrt_mul hx.le, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  ring

private theorem phase_dx {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun z => phaseDifference z y) x =
      (-1/4 : ℝ) * x ^ (-(3/2) : ℝ) * y ^ (-(1/2) : ℝ) := by
  have hd := ((Real.hasDerivAt_rpow_const (p := (-(1/2) : ℝ))
    (.inl hx.ne')).const_mul (1/2 : ℝ)).mul_const (y ^ (-(1/2) : ℝ))
  have he := hd.congr_of_eventuallyEq (f₁ := fun z => phaseDifference z y) (by
    filter_upwards [lt_mem_nhds hx] with z hz using phase_difference_pow hz hy)
  rw [he.deriv, show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num]
  ring

/-- Mixed derivative of the directional derivative, with the positive
factor 1/8 used in Lemma 3.1. -/
theorem phase_mixed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun w => deriv (fun z => phaseDifference z w) x) y =
      1 / (8 * x ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)) := by
  have hd := (Real.hasDerivAt_rpow_const (p := (-(1/2) : ℝ))
    (.inl hy.ne')).const_mul ((-1/4 : ℝ) * x ^ (-(3/2) : ℝ))
  have he := hd.congr_of_eventuallyEq
    (f₁ := fun w => deriv (fun z => phaseDifference z w) x) (by
    filter_upwards [lt_mem_nhds hy] with w hw using phase_dx hx hw)
  rw [he.deriv, show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num,
    Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  ring

/-! ## The finite-difference identity in the proof of Lemma 3.1 -/

private def gY (x y : ℝ) : ℝ := -Real.sqrt x / (2 * Real.sqrt y * (x + y))

private lemma hasDeriv_y {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (phase x) (gY x y) y := by
  have ay : 0 < y ^ (1/2 : ℝ) := by positivity
  have he := ((hasDerivAt_const y (x ^ (1/2 : ℝ))).div (root_deriv hy) ay.ne').arctan
  convert he using 1
  unfold gY
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have ea := Real.sq_sqrt hx.le
  have eb := Real.sq_sqrt hy.le
  generalize Real.sqrt x = a at ea ⊢
  generalize Real.sqrt y = b at eb ⊢
  simp only [← ea, ← eb] at hx hy ⊢
  have bn : b ≠ 0 := by intro h; simp [h] at hy
  have hn : b ^ 2 + a ^ 2 ≠ 0 := by linarith
  have hn' : a ^ 2 + b ^ 2 ≠ 0 := by linarith
  field_simp
  ring

private def shiftKernel (x y : ℝ) : ℝ :=
  (-1/4 : ℝ) * x ^ (-(1/2) : ℝ) * y ^ (-(3/2) : ℝ)

private lemma shift_int {x y h : ℝ} (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) :
    IntervalIntegrable (fun s => shiftKernel (x+s) (y-s)) volume 0 h := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  rw [uIcc_of_le hh] at hs
  have hp : 0 < x+s := by linarith [hs.1]
  have hq : 0 < y-s := by linarith [hs.2]
  apply ContinuousAt.continuousWithinAt
  unfold shiftKernel
  fun_prop (disch := first | exact hp.ne' | exact hq.ne' | left; positivity)

private lemma shift_formula {x y h : ℝ} (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) :
    (∫ s in (0:ℝ)..h, shiftKernel (x+s) (y-s)) = gY (x+h) (y-h) - gY x y := by
  let G := fun s : ℝ => -((x+s) ^ (1/2 : ℝ)) * (y-s) ^ (-(1/2) : ℝ) / (2*(x+y))
  have hG (s : ℝ) (hs : s ∈ uIcc 0 h) : HasDerivAt G (shiftKernel (x+s) (y-s)) s := by
    rw [uIcc_of_le hh] at hs
    have hp : 0 < x+s := by linarith [hs.1]
    have hq : 0 < y-s := by linarith [hs.2]
    have hc : 0 < x+y := by linarith
    have h1 := ((hasDerivAt_id' s).const_add x).rpow_const
      (p := (1/2 : ℝ)) (.inl hp.ne')
    have h2 := ((hasDerivAt_id' s).const_sub y).rpow_const
      (p := (-(1/2) : ℝ)) (.inl hq.ne')
    convert (h1.neg.mul h2).div_const (2*(x+y)) using 1
    dsimp [shiftKernel]
    rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num,
        show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num,
        show (x+s) ^ (1/2 : ℝ) = (x+s) ^ (-(1/2) : ℝ) * (x+s) by
          rw [← Real.rpow_add_one hp.ne']; norm_num,
        show (y-s) ^ (-(1/2) : ℝ) = (y-s) ^ (-(3/2) : ℝ) * (y-s) by
          rw [← Real.rpow_add_one hq.ne']; norm_num]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hG (shift_int hx hy hh)]
  unfold G gY
  rw [add_zero, sub_zero, Real.rpow_neg (by linarith : (0:ℝ) ≤ y-h),
      Real.rpow_neg (by linarith : (0:ℝ) ≤ y)]
  simp only [Real.sqrt_eq_rpow, show x + h + (y-h) = x+y by ring, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma step_formula {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 ≤ k) :
    (∫ t in (0:ℝ)..k,
      (1/8 : ℝ) * (1 / ((x+t) ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))) =
      shiftKernel (x+k) y - shiftKernel x y := by
  let G := fun t => shiftKernel (x+t) y
  have hd (t : ℝ) (ht : t ∈ uIcc 0 k) :
      HasDerivAt G ((1/8 : ℝ) * (1 / ((x+t) ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))) t := by
    rw [uIcc_of_le hk] at ht
    have hp : 0 < x+t := by linarith [ht.1]
    have h1 := ((hasDerivAt_id' t).const_add x).rpow_const
      (p := (-(1/2) : ℝ)) (.inl hp.ne')
    convert (h1.const_mul (-1/4 : ℝ)).mul_const (y ^ (-(3/2) : ℝ)) using 1
    dsimp
    rw [show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num,
      Real.rpow_neg hp.le, Real.rpow_neg hy.le]
    ring
  have hi : IntervalIntegrable
      (fun t : ℝ => (1/8 : ℝ) * (1 / ((x+t) ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))) volume 0 k := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hk] at ht
    have hp : 0 < x+t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact hp.ne' | positivity | left; positivity)
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  simp [G]

private lemma double_shift_formula {x y h r : ℝ}
    (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    (1/8 : ℝ) * (∫ s in (0:ℝ)..h, ∫ t in (0:ℝ)..r,
      1 / ((x+s+t) ^ (3/2 : ℝ) * (y-s) ^ (3/2 : ℝ))) =
    (gY (x+r+h) (y-h) - gY (x+r) y) - (gY (x+h) (y-h) - gY x y) := by
  have hx' : 0 < x+r := by linarith
  rw [← shift_formula hx' hy hh, ← shift_formula hx hy hh,
    ← integral_sub (shift_int hx' hy hh) (shift_int hx hy hh),
    ← integral_const_mul]
  refine integral_congr ?_
  intro s hs
  rw [uIcc_of_le hh] at hs
  dsimp
  rw [← integral_const_mul, add_right_comm x r s,
    step_formula (by linarith [hs.1]) (by linarith [hs.2]) hr]

/-- The two differences in §3. The scale A can be either sign of K−1. -/
def shifted (A x Q h k m : ℝ) : ℝ :=
  A * ((phase (x+Q*k+h) (Q*m-x-h) - phase (x+Q*k) (Q*m-x)) -
       (phase (x+h) (Q*m-x-h) - phase x (Q*m-x)))

/-- The derivative on the final progression in the proof of Lemma 3.1.
The two appearances of Q, in the prefactor and in the integration length,
are independent consequences of the chain rule and the lattice shift. -/
theorem shifted_derivative {x Q h k m : ℝ} (A : ℝ)
    (hx : 0 < x) (hy : h < Q*m-x) (hh : 0 ≤ h) (hr : 0 ≤ Q*k) :
    HasDerivAt (shifted A x Q h k)
      (Q*A/8 * (∫ s in (0:ℝ)..h, ∫ t in (0:ℝ)..Q*k,
        1 / ((x+s+t) ^ (3/2 : ℝ) * (Q*m-x-s) ^ (3/2 : ℝ)))) m := by
  have hd := ((hasDerivAt_id' m).const_mul Q).sub_const x
  have dh := hd.sub_const h
  have ha := (hasDeriv_y (show 0 < x+Q*k+h by linarith)
    (show 0 < Q*m-x-h by linarith)).comp m dh
  have hb := (hasDeriv_y (show 0 < x+Q*k by linarith)
    (show 0 < Q*m-x by linarith)).comp m hd
  have hc := (hasDeriv_y (show 0 < x+h by linarith)
    (show 0 < Q*m-x-h by linarith)).comp m dh
  have he := (hasDeriv_y hx (show 0 < Q*m-x by linarith)).comp m hd
  convert ((ha.sub hb).sub (hc.sub he)).const_mul A using 1
  rw [show Q*A/(8:ℝ) = Q*A*(1/8) by ring, mul_assoc,
    double_shift_formula hx hy hh hr]
  ring

private def curvature (x y : ℝ) := (1/8 : ℝ) *
  (1 / (x ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))

private lemma curvature_anti {x y X Y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x ≤ X) (hY : y ≤ Y) :
    curvature X Y ≤ curvature x y := by
  unfold curvature
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (Real.rpow_le_rpow hx.le hX (by norm_num))
    (Real.rpow_le_rpow hy.le hY (by norm_num)) (by positivity)
    (by have := hx.trans_le hX; positivity)

private lemma curvature_int {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 ≤ k) :
    IntervalIntegrable (fun t => curvature (x+t) y) volume 0 k := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le hk] at ht
  have hp : 0 < x+t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  unfold curvature
  fun_prop (disch := first | exact hp.ne' | positivity | left; positivity)

private def lineKernel (x y r s : ℝ) :=
    shiftKernel (x+r+s) (y-s) - shiftKernel (x+s) (y-s)

private theorem lineKernel_int {x y h r : ℝ}
    (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    IntervalIntegrable (lineKernel x y r) volume 0 h :=
  (shift_int (show 0 < x+r by linarith) hy hh).sub (shift_int hx hy hh)

private theorem lineKernel_eq {x y h r s : ℝ}
    (hx : 0 < x) (hy : h < y) (hr : 0 ≤ r) (hs : s ∈ Icc 0 h) :
    lineKernel x y r s = ∫ t in (0:ℝ)..r, curvature (x+s+t) (y-s) := by
  unfold lineKernel curvature
  rw [add_right_comm x r s, step_formula (by linarith [hs.1]) (by linarith [hs.2]) hr]

private theorem shifted_deriv_integral {x Q h k m : ℝ} (A : ℝ)
    (hx : 0 < x) (hy : h < Q*m-x) (hh : 0 ≤ h) (hr : 0 ≤ Q*k) :
    deriv (shifted A x Q h k) m =
      Q*A * (∫ s in (0:ℝ)..h, lineKernel x (Q*m-x) (Q*k) s) := by
  rw [(shifted_derivative A hx hy hh hr).deriv, div_eq_mul_one_div, mul_assoc,
      double_shift_formula hx hy hh hr]
  unfold lineKernel
  rw [integral_sub (shift_int (show 0 < x + Q*k by linarith) hy hh)
    (shift_int hx hy hh), shift_formula (by linarith) hy hh, shift_formula hx hy hh]

/-- Monotonicity for a nonnegative phase scale on the admissible progression.
For the other sign take the negative phase. -/
theorem shifted_deriv_anti {x Q h k m n A : ℝ} (hx : 0 < x)
    (hQ : 0 < Q) (hA : 0 ≤ A) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hm : h < Q*m-x) (hmn : m ≤ n) :
    deriv (shifted A x Q h k) n ≤ deriv (shifted A x Q h k) m := by
  have hr := mul_nonneg hQ.le hk
  have hc : Q*m-x ≤ Q*n-x := by nlinarith
  have hn := hm.trans_le hc
  rw [shifted_deriv_integral A hx hm hh hr, shifted_deriv_integral A hx hn hh hr]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQ.le hA)
  apply integral_mono_on hh (lineKernel_int hx hn hh hr) (lineKernel_int hx hm hh hr)
  intro s hs
  rw [lineKernel_eq hx hm hr hs, lineKernel_eq hx hn hr hs]
  have hxs : 0 < x+s := by linarith [hs.1]
  have hn' : 0 < Q*n-x-s := by linarith [hs.2]
  have hm' : 0 < Q*m-x-s := by linarith [hs.2]
  apply integral_mono_on hr (curvature_int hxs hn' hr) (curvature_int hxs hm' hr)
  intro t ht
  exact curvature_anti (by linarith [ht.1]) hm' le_rfl (by linarith)

private lemma curvature_scaled {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    curvature (2*u) (2*v) = curvature u v / 8 := by
  unfold curvature
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hv.le]
  have h2 : ((2:ℝ) ^ (3/2:ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  field_simp
  have he := congrArg (fun z : ℝ => z * u ^ (3/2 : ℝ) * v ^ (3/2 : ℝ)) h2
  dsimp only at he
  linarith only [he]

private theorem lineKernel_bounds {x y h r u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : u ≤ x) (hy : v ≤ y-h) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hx' : x+r+h ≤ 2*u) (hy' : y ≤ 2*v) :
    (h*r) * (curvature u v / 8) ≤ (∫ s in (0:ℝ)..h, lineKernel x y r s) ∧
    (∫ s in (0:ℝ)..h, lineKernel x y r s) ≤ (h*r) * curvature u v := by
  have px := hu.trans_le hx
  have py : h < y := by linarith
  have hi := lineKernel_int px py hh hr
  have hconst (a z : ℝ) : (∫ _t in (0:ℝ)..a, z) = a * z := by
    rw [integral_const, smul_eq_mul, sub_zero]
  rw [mul_assoc h r, mul_assoc h r, ← hconst h, ← hconst h,
      ← curvature_scaled hu hv]
  constructor
  · apply integral_mono_on hh (intervalIntegrable_const _) hi
    intro s hs
    rw [lineKernel_eq px py hr hs, ← hconst r]
    have px' : 0 < x+s := by linarith [hs.1]
    have py' : 0 < y-s := by linarith [hs.2]
    apply integral_mono_on hr (intervalIntegrable_const _) (curvature_int px' py' hr)
    intro t ht
    exact curvature_anti (by linarith [ht.1]) py' (by linarith [ht.2, hs.2]) (by linarith [hs.1])
  · apply integral_mono_on hh hi (intervalIntegrable_const _)
    intro s hs
    rw [lineKernel_eq px py hr hs, ← hconst r]
    have px' : 0 < x+s := by linarith [hs.1]
    have py' : 0 < y-s := by linarith [hs.2]
    apply integral_mono_on hr (curvature_int px' py' hr) (intervalIntegrable_const _)
    intro t ht
    exact curvature_anti hu hv (by linarith [hs.1, ht.1]) (by linarith [hs.2])

/-- Pointwise inequalities preceding the last exponential-sum estimate in §3.
The hypotheses on the endpoints put the entire parallelogram in its box. -/
theorem shifted_deriv_bounds {x Q h k m K U V : ℝ}
    (hK : 2 ≤ K) (hQ : 0 < Q) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hu : 0 < U) (hv : 0 < V)
    (hx : U ≤ x) (hy : V ≤ Q*m-x-h)
    (hx' : x+Q*k+h ≤ 2*U) (hy' : Q*m-x ≤ 2*V)
    (D₀ : ℝ) (hD : D₀ = (U*V) ^ (3/2 : ℝ) / (K*Q^2))
    (hsteps : h*k ≤ D₀) :
    h*k/(128*D₀) ≤ deriv (shifted (K-1) x Q h k) m ∧
    deriv (shifted (K-1) x Q h k) m ≤ h*k/(8*D₀) ∧ h*k/(8*D₀) ≤ 1/8 := by
  have hr := mul_nonneg hQ.le hk
  have hpK : 0 < K := by linarith
  have hDpos : 0 < D₀ := by rw [hD]; positivity
  have hc : 0 ≤ curvature U V := by unfold curvature; positivity
  rw [shifted_deriv_integral (K-1) (hu.trans_le hx) (by linarith) hh hr]
  obtain ⟨hl,hr'⟩ := lineKernel_bounds hu hv hx hy hh hr hx' hy'
  have hscale : 0 ≤ Q * (K-1) := mul_nonneg hQ.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hscale)
    calc
      _ = Q * (K/2) * ((h*(Q*k)) * (curvature U V / 8)) := by
        rw [hD, Real.mul_rpow hu.le hv.le]
        unfold curvature
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hQ.le)
        (by positivity)
  · refine le_trans (mul_le_mul_of_nonneg_left hr' hscale) ?_
    calc
      _ ≤ Q * K * ((h*(Q*k)) * curvature U V) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hQ.le) (by positivity)
      _ = _ := by
        rw [hD, Real.mul_rpow hu.le hv.le]
        unfold curvature
        field_simp
        ring
  · rw [div_le_iff₀ (by positivity)]
    linarith

end QuadraticTwists.Projection
