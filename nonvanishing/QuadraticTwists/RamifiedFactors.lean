import QuadraticTwists.LocalFactor

/-!
# The ramified local factors of 𝒢 (§20.3)

At primes dividing q_iq_j or lying in P, the manuscript's local entries reduce
to the constant term, plus F(1,p) = 1/(p−1) when p divides exactly one
conductor. With x = p^{-s}, y = p^{-v}, b = ψ(p), the local factors of 𝒢 are:

* `fC` (p divides both conductors): (1−x/p)(1−y/p);
* `fB` (p divides exactly one conductor): (1 + y/(p−1))(1−x/p)(1−y/p);
* `fD` (p ∈ P): (1−x/p)(1−y/p)(1−bxy/p)/((1−bx/p)(1−by/p)).

Their values at x = y = 1 give c_{Q_i}c_{Q_j}∏_{p∈P}(1−ψ(p)/p)^{-1}. We
prove that each normalized factor f(x,y)/f(1,1) is within
exp(8(|x−1|+|y−1|)/p) − 1 of one on the closed polydisk. Then:

* `ram_near_one`: over a set R of such primes, for Re s, Re v ≥ 0,
  |∏ f_p(s,v)/f_p(0,0) − 1| ≤ exp(8(|s|+|v|)∑_{p∈R}(log p)/p) − 1. With
  R ⊆ primeFactors n this is at most exp(8(|s|+|v|)(4 log 2·J + log 2)) − 1,
  J = `splitJ n` ≍ log log n. It tends to 0 when |s|+|v| ≤ U^{-1/2} and
  n ≤ K, which is where the log log bound is essential.
* `ram_size`: on the closed quadrant the normalized ramified product is at
  most e^{32}·J^{256}, a fixed power of 1 + log log n.
* `unram_size`: the unramified product is at most exp(1056·ζ(3/2)).
-/

noncomputable section
open Complex

namespace QuadraticTwists.Exceptions.Ratio

/-- Simple normalized factor (1 − az/p)/(1 − a/p). -/
def sr (p : ℝ) (a z : ℂ) : ℂ := (1 - a*z/p)/(1 - a/p)

theorem norm_p_sub {p : ℝ} (hp : 2 ≤ p) {c : ℂ} (hc : ‖c‖ ≤ 1) : p/2 ≤ ‖(p:ℂ) - c‖ := by
  have h := norm_sub_norm_le (p:ℂ) c
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h
  linarith

theorem sr_near {p : ℝ} (hp : 2 ≤ p) {a z : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖sr p a z - 1‖ ≤ 2 * ‖z - 1‖ / p := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by linarith)
  have hpa := norm_p_sub hp ha
  have hne : (p:ℂ) - a ≠ 0 := fun h => by rw [h, norm_zero] at hpa; linarith
  have e : sr p a z - 1 = a * (1 - z) / ((p:ℂ) - a) := by
    unfold sr
    rw [div_sub_one (by intro h; apply hne; field_simp at h ⊢; linear_combination h)]
    field_simp; ring
  rw [e, norm_div, norm_mul, div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev _ _
  rw [h1]
  have hp0' : (0:ℝ) ≤ p := by linarith
  have k1 : ‖a‖ * ‖z - 1‖ * p ≤ ‖z - 1‖ * p :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ha) hp0'
  have k2 : ‖z - 1‖ * p ≤ ‖z - 1‖ * (2 * ‖(p:ℂ) - a‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  linarith

theorem sr_inv_near {p : ℝ} (hp : 2 ≤ p) {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖(sr p a z)⁻¹ - 1‖ ≤ 2 * ‖z - 1‖ / p := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by linarith)
  have haz : ‖a*z‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg z]
  have hpaz := norm_p_sub hp haz
  have hpa := norm_p_sub hp ha
  have hne : (p:ℂ) - a*z ≠ 0 := fun h => by rw [h, norm_zero] at hpaz; linarith
  have hne' : (p:ℂ) - a ≠ 0 := fun h => by rw [h, norm_zero] at hpa; linarith
  have e : (sr p a z)⁻¹ - 1 = a * (z - 1) / ((p:ℂ) - a*z) := by
    unfold sr
    have h1 : (1:ℂ) - a*z/p = ((p:ℂ) - a*z)/p := by field_simp
    have h2 : (1:ℂ) - a/p = ((p:ℂ) - a)/p := by field_simp
    rw [h1, h2, inv_div, div_div_div_cancel_right₀ hp0, div_sub_one hne]
    ring
  rw [e, norm_div, norm_mul, div_le_div_iff₀ (by linarith) (by linarith)]
  have hp0' : (0:ℝ) ≤ p := by linarith
  have k1 : ‖a‖ * ‖z - 1‖ * p ≤ ‖z - 1‖ * p :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ha) hp0'
  have k2 : ‖z - 1‖ * p ≤ ‖z - 1‖ * (2 * ‖(p:ℂ) - a*z‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  linarith

/-- Products of near-one factors, exponential form. -/
theorem mul_near {u v : ℂ} {α β : ℝ} (hu : ‖u - 1‖ ≤ Real.exp α - 1)
    (hv : ‖v - 1‖ ≤ Real.exp β - 1) : ‖u * v - 1‖ ≤ Real.exp (α + β) - 1 := by
  have hv' : ‖v‖ ≤ Real.exp β := by
    have := norm_add_le (v - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have e : u * v - 1 = (u - 1) * v + (v - 1) := by ring
  rw [e, Real.exp_add]
  have ha : 0 ≤ Real.exp α - 1 := (norm_nonneg _).trans hu
  calc ‖(u - 1) * v + (v - 1)‖ ≤ ‖u - 1‖ * ‖v‖ + ‖v - 1‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ (Real.exp α - 1) * Real.exp β + (Real.exp β - 1) := by gcongr
    _ = Real.exp α * Real.exp β - 1 := by ring

theorem near_of_le {u : ℂ} {c : ℝ} (h : ‖u - 1‖ ≤ c) : ‖u - 1‖ ≤ Real.exp c - 1 := by
  have := Real.add_one_le_exp c; linarith

theorem prod_near {ι : Type*} (S : Finset ι) (f : ι → ℂ) (c : ι → ℝ)
    (h : ∀ i ∈ S, ‖f i - 1‖ ≤ Real.exp (c i) - 1) :
    ‖∏ i ∈ S, f i - 1‖ ≤ Real.exp (∑ i ∈ S, c i) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_near (h a (Finset.mem_insert_self a S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## The three ramified types -/

def fC (p : ℝ) (x y : ℂ) : ℂ := (1 - x/p) * (1 - y/p)
def fB (p : ℝ) (x y : ℂ) : ℂ := (1 + y/((p:ℂ) - 1)) * (1 - x/p) * (1 - y/p)
def fD (p : ℝ) (b x y : ℂ) : ℂ :=
  (1 - x/p) * (1 - y/p) * (1 - b*x*y/p) / ((1 - b*x/p) * (1 - b*y/p))

theorem one_sub_ne {p : ℝ} (hp : 2 ≤ p) {c : ℂ} (hc : ‖c‖ ≤ 1) : (1:ℂ) - c/p ≠ 0 := by
  have := one_sub_small hp hc
  intro h; rw [h, norm_zero] at this; linarith

theorem fC_ratio {p : ℝ} (hp : 2 ≤ p) (x y : ℂ) :
    fC p x y / fC p 1 1 = sr p 1 x * sr p 1 y := by
  have h1 := one_sub_ne hp (c := 1) (by simp)
  unfold fC sr; field_simp

theorem fB_ratio {p : ℝ} (hp : 2 ≤ p) (x y : ℂ) :
    fB p x y / fB p 1 1 = (1 - (1 - y)/p) * sr p 1 x * sr p 1 y := by
  have h1 := one_sub_ne hp (c := 1) (by simp)
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by linarith)
  have hp1 : (p:ℂ) - 1 ≠ 0 := by
    rw [show (p:ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (show p - 1 ≠ 0 by linarith)
  have hq : (1:ℂ) + 1/((p:ℂ) - 1) ≠ 0 := by
    rw [show (1:ℂ) + 1/((p:ℂ) - 1) = (p:ℂ)/((p:ℂ) - 1) by field_simp]
    exact div_ne_zero hp0 hp1
  unfold fB sr
  field_simp
  ring

theorem fD_ratio {p : ℝ} (hp : 2 ≤ p) {b : ℂ} (hb : ‖b‖ ≤ 1) {x y : ℂ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    fD p b x y / fD p b 1 1 =
      sr p 1 x * sr p 1 y * sr p b (x*y) * (sr p b x)⁻¹ * (sr p b y)⁻¹ := by
  have hq : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by linarith)
  have nz : ∀ c : ℂ, ‖c‖ ≤ 1 → (p:ℂ) - c ≠ 0 := fun c hc h => by
    have := norm_p_sub hp hc; rw [h, norm_zero] at this; linarith
  have h1 := nz 1 (by simp)
  have hb' := nz b hb
  have hbx := nz (b*x) (by rw [norm_mul]; nlinarith [norm_nonneg b, norm_nonneg x])
  have hby := nz (b*y) (by rw [norm_mul]; nlinarith [norm_nonneg b, norm_nonneg y])
  have hbxy := nz (b*x*y) (by
    rw [norm_mul, norm_mul]
    have := mul_le_one₀ hb (norm_nonneg x) hx
    exact mul_le_one₀ this (norm_nonneg y) hy)
  have r : ∀ c : ℂ, (1:ℂ) - c/p = ((p:ℂ) - c)/p := fun c => by field_simp
  have hL : fD p b x y = ((p:ℂ) - x) * ((p:ℂ) - y) * ((p:ℂ) - b*x*y) /
      ((p:ℂ) * (((p:ℂ) - b*x) * ((p:ℂ) - b*y))) := by
    unfold fD; simp only [r]; field_simp; ring
  have h11 : fD p b 1 1 = ((p:ℂ) - 1)^2 / ((p:ℂ) * ((p:ℂ) - b)) := by
    unfold fD; simp only [r, mul_one]; field_simp; ring
  have sr_eq : ∀ a z : ℂ, sr p a z = ((p:ℂ) - a*z)/((p:ℂ) - a) := fun a z => by
    unfold sr; rw [r, r, div_div_div_cancel_right₀ hq]
  have hR : sr p 1 x * sr p 1 y * sr p b (x*y) * (sr p b x)⁻¹ * (sr p b y)⁻¹ =
      ((p:ℂ) - x) * ((p:ℂ) - y) * ((p:ℂ) - b*x*y) * ((p:ℂ) - b) /
        (((p:ℂ) - 1)^2 * (((p:ℂ) - b*x) * ((p:ℂ) - b*y))) := by
    rw [sr_eq, sr_eq, sr_eq, sr_eq, sr_eq, inv_div, inv_div]
    simp only [div_mul_div_comm, one_mul]
    rw [div_eq_div_iff (by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h1) hb') hbx) hby)
      (mul_ne_zero (pow_ne_zero 2 h1) (mul_ne_zero hbx hby))]
    ring
  rw [hL, h11, hR]
  generalize (p:ℂ) = q at *
  rw [div_div_div_eq, div_eq_div_iff (by
      exact mul_ne_zero (mul_ne_zero hq (mul_ne_zero hbx hby)) (pow_ne_zero 2 h1))
    (mul_ne_zero (pow_ne_zero 2 h1) (mul_ne_zero hbx hby))]
  ring

theorem fB_near {p : ℝ} (hp : 2 ≤ p) {x y : ℂ} :
    ‖fB p x y / fB p 1 1 - 1‖ ≤ Real.exp (8 * (‖x - 1‖ + ‖y - 1‖) / p) - 1 := by
  rw [fB_ratio hp]
  have hp0 : (0:ℝ) < p := by linarith
  have h0 : ‖(1 - (1 - y)/p) - 1‖ ≤ ‖y - 1‖ / p := by
    rw [show (1:ℂ) - (1 - y)/p - 1 = (y - 1)/p by ring, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp0]
  have h := mul_near (mul_near (near_of_le h0) (near_of_le (sr_near hp (a := 1) (z := x) (by simp))))
    (near_of_le (sr_near hp (a := 1) (z := y) (by simp)))
  refine h.trans (by gcongr; rw [div_add_div_same, div_add_div_same, div_le_div_iff_of_pos_right hp0]
                     nlinarith [norm_nonneg (x - 1), norm_nonneg (y - 1)])

theorem fC_near {p : ℝ} (hp : 2 ≤ p) {x y : ℂ} :
    ‖fC p x y / fC p 1 1 - 1‖ ≤ Real.exp (8 * (‖x - 1‖ + ‖y - 1‖) / p) - 1 := by
  rw [fC_ratio hp]
  have hp0 : (0:ℝ) < p := by linarith
  have h := mul_near (near_of_le (sr_near hp (a := 1) (z := x) (by simp)))
    (near_of_le (sr_near hp (a := 1) (z := y) (by simp)))
  refine h.trans (by gcongr; rw [div_add_div_same, div_le_div_iff_of_pos_right hp0]
                     nlinarith [norm_nonneg (x - 1), norm_nonneg (y - 1)])

theorem fD_near {p : ℝ} (hp : 2 ≤ p) {b x y : ℂ} (hb : ‖b‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) :
    ‖fD p b x y / fD p b 1 1 - 1‖ ≤ Real.exp (8 * (‖x - 1‖ + ‖y - 1‖) / p) - 1 := by
  rw [fD_ratio hp hb hx hy]
  have hp0 : (0:ℝ) < p := by linarith
  have hxy : ‖x*y - 1‖ ≤ ‖x - 1‖ + ‖y - 1‖ := by
    have := mono_sub_one_le hx hy 1 1; simpa using this
  have hxy' : 2 * ‖x*y - 1‖ / p ≤ 2 * (‖x - 1‖ + ‖y - 1‖) / p := by gcongr
  have h := mul_near (mul_near (mul_near (mul_near
    (near_of_le (sr_near hp (a := 1) (z := x) (by simp)))
    (near_of_le (sr_near hp (a := 1) (z := y) (by simp))))
    (near_of_le ((sr_near hp (a := b) (z := x*y) hb).trans hxy')))
    (near_of_le (sr_inv_near hp hb hx)))
    (near_of_le (sr_inv_near hp hb hy))
  refine h.trans (by gcongr; rw [div_add_div_same, div_add_div_same, div_add_div_same,
    div_add_div_same, div_le_div_iff_of_pos_right hp0]
                     nlinarith [norm_nonneg (x - 1), norm_nonneg (y - 1)])

/-- Ramified data: each prime of R carries a normalized local factor that is
within exp(8(|x−1|+|y−1|)/p) − 1 of one. This holds for `fB`, `fC` and `fD`. -/
theorem ram_near_one (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (ρ : ℕ → ℂ → ℂ → ℂ)
    (hρ : ∀ p ∈ R, ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖ρ p x y - 1‖ ≤ Real.exp (8 * (‖x - 1‖ + ‖y - 1‖) / p) - 1)
    {s v : ℂ} (hs : 0 ≤ s.re) (hv : 0 ≤ v.re) :
    ‖∏ p ∈ R, ρ p ((p:ℂ)^(-s)) ((p:ℂ)^(-v)) - 1‖ ≤
      Real.exp (8 * (‖s‖ + ‖v‖) * ∑ p ∈ R, Real.log p / p) - 1 := by
  rw [Finset.mul_sum]
  refine prod_near R _ _ fun p hp => ?_
  have h2 := (hR p hp).two_le
  have hp0 : (0:ℝ) < p := by exact_mod_cast (hR p hp).pos
  obtain ⟨hx1, hx2⟩ := cpow_near_one h2 hs
  obtain ⟨hy1, hy2⟩ := cpow_near_one h2 hv
  refine (hρ p hp _ _ hx1 hy1).trans ?_
  gcongr
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hp0]
  nlinarith

/-- With R inside the prime factors of n (n = q_iq_j∏_{p∈P}p ≤ K·const in
§20.3), the ramified part is within exp(8(|s|+|v|)(4 log 2·J + log 2)) − 1
of one. -/
theorem ram_near_one_split (n : ℕ) (R : Finset ℕ) (hRn : R ⊆ n.primeFactors)
    (ρ : ℕ → ℂ → ℂ → ℂ)
    (hρ : ∀ p ∈ R, ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖ρ p x y - 1‖ ≤ Real.exp (8 * (‖x - 1‖ + ‖y - 1‖) / p) - 1)
    {s v : ℂ} (hs : 0 ≤ s.re) (hv : 0 ≤ v.re) :
    ‖∏ p ∈ R, ρ p ((p:ℂ)^(-s)) ((p:ℂ)^(-v)) - 1‖ ≤
      Real.exp (8 * (‖s‖ + ‖v‖) * (4 * Real.log 2 * splitJ n + Real.log 2)) - 1 := by
  refine (ram_near_one R (fun p hp => Nat.prime_of_mem_primeFactors (hRn hp)) ρ hρ hs hv).trans ?_
  gcongr
  refine (Finset.sum_le_sum_of_subset_of_nonneg hRn fun p _ _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)).trans ?_
  exact primeFactors_logrecip n

/-- Size of the normalized ramified product on the closed polydisk:
at most e^{32}·J^{256}, a fixed power of 1 + log log n. -/
theorem ram_size (n : ℕ) (R : Finset ℕ) (hRn : R ⊆ n.primeFactors)
    (ρ : ℕ → ℂ → ℂ → ℂ)
    (hρ : ∀ p ∈ R, ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖ρ p x y - 1‖ ≤ Real.exp (8 * (‖x - 1‖ + ‖y - 1‖) / p) - 1)
    (x y : ℕ → ℂ) (hx : ∀ p, ‖x p‖ ≤ 1) (hy : ∀ p, ‖y p‖ ≤ 1) :
    ‖∏ p ∈ R, ρ p (x p) (y p)‖ ≤ Real.exp 32 * (splitJ n : ℝ)^256 := by
  have hb : ∀ p ∈ R, ‖ρ p (x p) (y p) - 1‖ ≤ Real.exp (32 * (1/(p:ℝ))) - 1 := by
    intro p hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hRn hp)).pos
    refine (hρ p hp _ _ (hx p) (hy p)).trans ?_
    gcongr
    have h1 : ‖x p - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; linarith [hx p])
    have h2 : ‖y p - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; linarith [hy p])
    rw [mul_one_div, div_le_div_iff_of_pos_right hp0]; linarith
  have h := prod_near R _ _ hb
  have hsize : ‖∏ p ∈ R, ρ p (x p) (y p)‖ ≤ Real.exp (∑ p ∈ R, 32 * (1/(p:ℝ))) := by
    have := norm_add_le (∏ p ∈ R, ρ p (x p) (y p) - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  refine hsize.trans ?_
  have hsum : ∑ p ∈ R, 32 * (1/(p:ℝ)) ≤ 32 * (8 * Real.log (splitJ n) + 1) := by
    rw [← Finset.mul_sum]
    gcongr
    refine (Finset.sum_le_sum_of_subset_of_nonneg hRn fun p _ _ => by positivity).trans ?_
    exact primeFactors_recip n
  refine (Real.exp_le_exp.mpr hsum).trans (le_of_eq ?_)
  have hJ : (0:ℝ) < splitJ n := by unfold splitJ; positivity
  rw [show 32 * (8 * Real.log (splitJ n) + 1) = 32 + ((256:ℕ):ℝ) * Real.log (splitJ n) by
    push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hJ]

/-- Size of the unramified product on the closed polydisk: at most exp(1056 ζ(3/2)). -/
theorem unram_size (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (b x y : ℕ → ℂ)
    (hb : ∀ p, ‖b p‖ ≤ 1) (hx : ∀ p, ‖x p‖ ≤ 1) (hy : ∀ p, ‖y p‖ ≤ 1) :
    ‖∏ p ∈ S, Gloc p (b p) (x p) (y p)‖ ≤ Real.exp (1056 * zeta32) := by
  have hterm : ∀ p ∈ S, ‖Gloc p (b p) (x p) (y p) - 1‖ ≤
      Real.exp (1056 * (p:ℝ)^(-(3/2:ℝ))) - 1 := by
    intro p hp
    have h2' : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    refine near_of_le ((gloc_bound h2' (hb p) (hx p) (hy p)).trans ?_)
    have hl : 1/((p:ℝ) - 1)^2 ≤ 4 * (p:ℝ)^(-(3/2:ℝ)) := by
      have hp0 : (0:ℝ) < p := by linarith
      have hr : (p:ℝ)^(-(3/2:ℝ)) = 1/((p:ℝ) * √(p:ℝ)) := by
        rw [Real.rpow_neg hp0.le, Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num,
          Real.rpow_add hp0, Real.rpow_one]
        ring
      have hs : √(p:ℝ) ≤ p := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hs0 : 0 < √(p:ℝ) := Real.sqrt_pos.mpr hp0
      rw [hr, div_le_iff₀ (by nlinarith)]
      rw [show 4 * (1 / ((p:ℝ) * √(p:ℝ))) * ((p:ℝ) - 1)^2 =
        4 * ((p:ℝ) - 1)^2 / ((p:ℝ) * √(p:ℝ)) by ring, le_div_iff₀ (by positivity)]
      have : (p:ℝ) * √(p:ℝ) ≤ (p:ℝ)^2 := by nlinarith
      nlinarith
    calc 264 / ((p:ℝ) - 1)^2 = 264 * (1/((p:ℝ) - 1)^2) := by ring
      _ ≤ 264 * (4 * (p:ℝ)^(-(3/2:ℝ))) := by gcongr
      _ = 1056 * (p:ℝ)^(-(3/2:ℝ)) := by ring
  have h := prod_near S _ _ hterm
  have hsize : ‖∏ p ∈ S, Gloc p (b p) (x p) (y p)‖ ≤
      Real.exp (∑ p ∈ S, 1056 * (p:ℝ)^(-(3/2:ℝ))) := by
    have := norm_add_le (∏ p ∈ S, Gloc p (b p) (x p) (y p) - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  refine hsize.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  gcongr
  exact Summable.sum_le_tsum S (fun n _ => by positivity) summable_32

end QuadraticTwists.Exceptions.Ratio
