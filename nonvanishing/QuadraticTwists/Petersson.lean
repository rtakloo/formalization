import Mathlib.Analysis.Calculus.ParametricIntegral
import QuadraticTwists.TraceError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Petersson bounds for the first moment, §5

The sole external assumption is the classical Petersson identity. We
prove the Bessel power bound from the angular integral by differentiation
and induction, and use the exponential series for the factorial estimate.
A telescoping rational majorant handles every modulus at once.
-/

noncomputable section
namespace QuadraticTwists.Arithmetic.Petersson

open Real Filter Finset Topology Sieve TraceError

def bessel (ν : ℕ) (t : ℝ) :=
  (∫ x in (0:ℝ)..π, cos ((ν:ℝ)*x - t*sin x)) / π

theorem bessel_unit (ν : ℕ) (t : ℝ) : |bessel ν t| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := π) (f := fun x : ℝ => cos ((ν:ℝ)*x - t*sin x))
    (C := 1) (fun _ _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [bessel,abs_div,abs_of_pos Real.pi_pos,div_le_iff₀ Real.pi_pos]
  simpa [Real.norm_eq_abs,abs_of_pos Real.pi_pos] using h

open MeasureTheory

def kernel (m : ℕ) (t x : ℝ) := cos ((m:ℝ)*x - t*sin x)
def kernel' (m : ℕ) (t x : ℝ) := sin ((m:ℝ)*x - t*sin x) * sin x

theorem bessel_diff (m : ℕ) (t : ℝ) :
    HasDerivAt (bessel m) ((∫ x in (0:ℝ)..π, kernel' m t x) / π) t := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) π)
  have hc (u : ℝ) : Continuous (kernel m u) := by unfold kernel; fun_prop
  have hc' : Continuous (kernel' m t) := by unfold kernel'; fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := kernel m) (F' := kernel' m) (bound := fun _ => (1:ℝ)) (x₀ := t)
    (show (0:ℝ) < 1 by norm_num) (Filter.Eventually.of_forall fun u =>
      (hc u).aestronglyMeasurable) ((hc t).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hc'.aestronglyMeasurable (Filter.Eventually.of_forall fun x u _ => by
      rw [Real.norm_eq_abs,kernel',abs_mul]
      exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _))
    (integrable_const _) (Filter.Eventually.of_forall fun x u _ => by
      unfold kernel kernel'
      convert (((hasDerivAt_id' u).mul_const (sin x)).const_sub ((m:ℝ)*x)).cos using 1
      ring)
  unfold bessel
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  exact hd.2.div_const π

/-- The derivative of t^(n+1) J_{n+1}(t). The extra term is the
integral of a θ-derivative with vanishing boundary contribution. -/
theorem recurrence (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => u^(n+1)*bessel (n+1) u) (t^(n+1)*bessel n t) t := by
  let f := fun x : ℝ => ((↑(n+1:ℕ):ℝ)-t*cos x) * kernel (n+1) t x
  have hf : Continuous f := by unfold f kernel; fun_prop
  have he (x : ℝ) (_ : x ∈ Set.uIcc 0 π) :
      HasDerivAt (fun y => sin ((↑(n+1:ℕ):ℝ)*y - t*sin y)) (f x) x := by
    unfold f kernel
    convert (((hasDerivAt_id' x).const_mul ((↑(n+1:ℕ):ℝ))).sub
      ((hasDerivAt_sin x).const_mul t)).sin using 1
    ring
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt he (hf.intervalIntegrable _ _)
  simp only [sin_pi,sin_zero,mul_zero,sub_zero,sin_nat_mul_pi] at hz
  convert (((hasDerivAt_id' t).pow (n+1)).mul (bessel_diff (n+1) t)) using 1
  have hi (m : ℕ) : Continuous (kernel m t) := by unfold kernel; fun_prop
  have hj : Continuous (kernel' (n+1) t) := by unfold kernel'; fun_prop
  have hl : (∫ x in (0:ℝ)..π, f x) =
      ((↑(n+1:ℕ):ℝ) * (∫ x in (0:ℝ)..π, kernel (n+1) t x) +
      t * (∫ x in (0:ℝ)..π, kernel' (n+1) t x)) -
      t * (∫ x in (0:ℝ)..π, kernel n t x) := by
    have h₁ := (hi (n+1)).intervalIntegrable (μ := volume) 0 π
    have h₂ := hj.intervalIntegrable (μ := volume) 0 π
    have h₃ := (hi n).intervalIntegrable (μ := volume) 0 π
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (h₁.const_mul _) (h₂.const_mul _),← intervalIntegral.integral_sub
      ((h₁.const_mul _).add (h₂.const_mul _)) (h₃.const_mul _)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [f,kernel,kernel']
    rw [show (n:ℝ)*x-t*sin x = ((↑(n+1:ℕ):ℝ)*x-t*sin x)-x by push_cast; ring,cos_sub _ x]
    ring
  rw [hz] at hl
  have hc : t * (∫ x in (0:ℝ)..π, kernel n t x) =
      ((↑(n+1:ℕ):ℝ) * (∫ x in (0:ℝ)..π, kernel (n+1) t x) +
        t * (∫ x in (0:ℝ)..π, kernel' (n+1) t x)) := by linarith only [hl]
  unfold bessel
  unfold kernel at hc
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp
  push_cast at hc
  linarith only [congrArg (fun u : ℝ => t^n * u) hc]

/-- Integrate the recurrence from zero, starting at |J₀| ≤ 1. -/
theorem bessel_power (n : ℕ) (t : ℝ) (ht : 0 < t) :
    |bessel n t| ≤ (t/2)^n / (n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simpa using bessel_unit 0 t
  | succ n ih =>
    have hc : Continuous (bessel n) := continuous_iff_continuousAt.mpr fun u =>
      (bessel_diff n u).continuousAt
    have hf : Continuous (fun x : ℝ => x^(n+1)*bessel n x) := by fun_prop
    have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => recurrence n u) (hf.intervalIntegrable 0 t)
    simp only [zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero] at hs
    have hp : 0 < t^(n+1) := by positivity
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp, ← abs_mul,← hs,abs_of_pos hp]
    apply (intervalIntegral.abs_integral_le_integral_abs ht.le).trans
    let d : ℝ := 2^n * n.factorial
    have hd : 0 < d := by unfold d; positivity
    calc
      _ ≤ ∫ x in (0:ℝ)..t, x^(2*n+1)/d := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hf.abs.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun x : ℝ => x^(2*n+1)/d)).intervalIntegrable _ _)
        intro x hx
        have hx' := hx.1
        rw [abs_mul,abs_of_pos (by positivity : 0 < x^(n+1))]
        apply (mul_le_mul_of_nonneg_left (ih x hx') (by positivity : 0 ≤ x^(n+1))).trans_eq
        unfold d
        rw [show 2*n+1 = (n+1)+n by omega,pow_add,div_pow]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_div,integral_pow,zero_pow (Nat.succ_ne_zero _),
            sub_zero,show 2*n+1+1 = (n+1)+(n+1) by omega,pow_add,
            div_pow,Nat.factorial_succ,pow_succ (2:ℝ)]
        unfold d
        push_cast
        field_simp
        ring

def summand (r n c : ℕ) (a : Fin c) : ℂ :=
  if a.val.Coprime c then
    Complex.exp (((2 * π * ((a.val:ℝ) * r + (((a.val : ZMod c)⁻¹).val : ℝ)*n) / c : ℝ) : ℂ)
      * Complex.I)
  else 0

def kloosterman (r n c : ℕ) := ∑ a : Fin c, summand r n c a

theorem kloosterman_bound (r n c : ℕ) : ‖kloosterman r n c‖ ≤ (c:ℝ) := by
  calc
    _ ≤ ∑ a : Fin c, ‖summand r n c a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin c, (1:ℝ) := by
      apply sum_le_sum
      intro a _
      unfold summand
      split
      · rw [Complex.norm_exp_ofReal_mul_I]
      · simp
    _ = _ := by simp

def order (J : Instance) := 2*J.F.halfWeight-1

theorem order_eq (J : Instance) : (order J:ℝ)+1 = K J := by
  have h := J.F.weight_pos
  unfold order K
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

def argument (r n c : ℕ) := 4*π*√((r:ℝ)*n)/c

def term (J : Instance) (r n c : ℕ) : ℂ :=
  (2*π : ℝ) * ((-1:ℂ)^J.F.halfWeight) * (kloosterman r n c / c)
    * bessel (order J) (argument r n c)

/-- The Petersson identity uses the unnormalized trace, even weight,
positive indices and level one. This is (2.1) of Lau, cited in §5,
with his angular representation (i) following (2.2). -/
structure Inputs : Prop where
  formula : ∀ J : Instance, 4 ≤ K J → ∀ r n : ℕ, 0 < r → 0 < n →
    Tendsto (fun N : ℕ => ∑ m ∈ range N, term J r n (m+1)) atTop
      (𝓝 ((off J r n : ℝ) : ℂ))

theorem term_bound (J : Instance) (r n : ℕ) {c : ℕ} (hc : 0 < c) :
    ‖term J r n c‖ ≤ 2*π * |bessel (order J) (argument r n c)| := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  rw [term,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2*π),norm_pow,norm_neg,norm_one,one_pow,mul_one,
      norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) ((div_le_one hc').mpr (kloosterman_bound r n c)))
    (abs_nonneg _)


def B := 4*π*exp 1

theorem B_pos : 0 < B := by unfold B; positivity

def height (J : Instance) (r n : ℕ) := B*√((r:ℝ)*n)/K J

variable {J : Instance} {r n : ℕ}

theorem height_pos (hr : 0 < r) (hn : 0 < n) : 0 < height J r n := by
  have hk : 0 < K J := by linarith [weight_gt J]
  have hb := B_pos
  unfold height
  positivity

/-- The inequality ν^ν / ν! ≤ exp ν, directly from the exponential
series, replaces the coarse form of Stirling used in §5. -/
theorem power_scale {ν : ℕ} {k t : ℝ} (hν : (ν:ℝ)+1 = k) (hk : 2 ≤ k) (ht : 0 < t) :
    (t/2)^ν / (ν.factorial:ℝ) ≤ (t*exp 1/k)^ν := by
  have hv : 0 < (ν:ℝ) := by linarith
  have hk' : 0 < k := by linarith
  calc
    _ = (t/(2*ν))^ν * ((ν:ℝ)^ν / (ν.factorial:ℝ)) := by
      rw [div_pow,div_pow,mul_pow]
      field_simp
      ring
    _ ≤ (t/(2*ν))^ν * exp ν :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ hv.le _) (by positivity)
    _ = (t*exp 1/(2*ν))^ν := by
      rw [show exp (ν:ℝ) = exp 1 ^ ν by rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hk' (by linarith)) _

theorem bessel_scale (hk : 4 ≤ K J) (hr : 0 < r) (hn : 0 < n)
    {c : ℕ} (hc : 0 < c) :
    |bessel (order J) (argument r n c)| ≤ (height J r n/c)^(order J) := by
  have ht : 0 < argument r n c := by unfold argument; positivity
  apply (bessel_power _ _ ht).trans
  apply (power_scale (order_eq J) (by linarith) ht).trans_eq
  unfold argument height B
  congr 1
  ring

/-- A telescoping substitute for splitting off the first term and
integrating the rest of the tail. The shift is the real height h. -/
def potential (h : ℝ) (m : ℕ) := 4*h^2 / (h+m)
def diff (h : ℝ) (m : ℕ) := potential h m - potential h (m+1)

variable {h : ℝ}

theorem diff_eq (hh : 0 < h) (m : ℕ) :
    diff h m = 4*h^2 / ((h+m)*(h+(↑(m+1:ℕ):ℝ))) := by
  unfold diff potential
  push_cast
  field_simp
  ring

theorem majorize_low (hh : 0 < h) {m : ℕ} (hm : ((m+1:ℕ):ℝ) ≤ h) :
    1 ≤ diff h m := by
  rw [diff_eq hh,le_div_iff₀ (by positivity),one_mul]
  push_cast at *
  calc
    _ ≤ (2*h)*(2*h) := mul_le_mul (by linarith) (by linarith)
      (by positivity) (by positivity)
    _ = _ := by ring

theorem majorize_high (hh : 0 < h) {m : ℕ} (hm : h ≤ ((m+1:ℕ):ℝ)) :
    (h/((m+1:ℕ):ℝ))^2 ≤ diff h m := by
  let c := ((m+1:ℕ):ℝ)
  have hc : 0 < c := by unfold c; positivity
  have he : h+m ≤ 2*c := by unfold c; push_cast at *; linarith
  have he' : h+c ≤ 2*c := by change h ≤ c at hm; linarith
  rw [diff_eq hh]
  calc
    _ = 4*h^2 / ((2*c)*(2*c)) := by
      change (h/c)^2 = _
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul he he' (by positivity) (by positivity))

theorem bound_by_diff {f : ℕ → ℂ} {a : ℂ} {C : ℝ}
    (hf : Tendsto (fun N : ℕ => ∑ m ∈ range N, f m) atTop (𝓝 a)) (hh : 0 < h) (hc : 0 ≤ C)
    (hb : ∀ m, ‖f m‖ ≤ C * diff h m) :
    ‖a‖ ≤ C * (4*h) := by
  apply le_of_tendsto hf.norm
  refine Eventually.of_forall fun N => ?_
  calc
    _ ≤ ∑ m ∈ range N, C * diff h m :=
      (norm_sum_le _ _).trans (sum_le_sum fun m _ => hb m)
    _ = C * (potential h 0 - potential h N) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun x => C * x) (sum_range_sub' (potential h) N)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      have hp : 0 ≤ potential h N := by unfold potential; positivity
      rw [show potential h 0 = 4*h by simp only [potential,Nat.cast_zero,add_zero]; field_simp; ring]
      exact sub_le_self _ hp


theorem order_ge (hk : 4 ≤ K J) : 2 ≤ order J := by
  exact_mod_cast (show (2:ℝ) ≤ order J by linarith [order_eq J])

theorem all_terms (hk : 4 ≤ K J) (hr : 0 < r) (hn : 0 < n)
    (m : ℕ) : ‖term J r n (m+1)‖ ≤ 2 * π * diff (height J r n) m := by
  have hh := height_pos (J := J) hr hn
  apply (term_bound J r n (Nat.succ_pos m)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*π)
  rcases le_total ((m+1:ℕ):ℝ) (height J r n) with hc|hc
  · exact (bessel_unit _ _).trans (majorize_low hh hc)
  · have hl := (div_le_one (by positivity : 0 < ((m+1:ℕ):ℝ))).mpr hc
    exact (bessel_scale hk hr hn (Nat.succ_pos m)).trans
      ((pow_le_pow_of_le_one (by positivity) hl (order_ge hk)).trans (majorize_high hh hc))

theorem all_moduli (H : Inputs) (hk : 4 ≤ K J) (hr : 0 < r) (hn : 0 < n) :
    |off J r n| ≤ 2*π*(4*height J r n) := by
  have h := bound_by_diff (f := fun m => term J r n (m+1)) (H.formula J hk r n hr hn)
    (height_pos hr hn) (by positivity) (all_terms hk hr hn)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

theorem full (H : Inputs) (hk : 4 ≤ K J) (hr : 1 ≤ (r:ℝ)) (hrk : (r:ℝ) ≤ K J)
    (hn : 0 < n) : |off J r n| ≤ (8*π*B)*√(n:ℝ) := by
  have hr' : 0 < r := by exact_mod_cast (show 0 < (r:ℝ) by linarith)
  have hb := B_pos
  have hh : height J r n ≤ B*√(n:ℝ) := by
    rw [height,Real.sqrt_mul (Nat.cast_nonneg _),div_le_iff₀ (by linarith : 0 < K J)]
    have hs : √(r:ℝ) ≤ K J :=
      (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity :
      0 ≤ √(n:ℝ))) hb.le).trans_eq (by ring)
  apply (all_moduli H hk hr' hn).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num :
    (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 2*π)).trans_eq (by ring)

variable {η A : ℝ}

theorem short_height (hb : B ≤ K J ^ (η/8))
    (hrn : (r:ℝ)*n ≤ K J ^ (2-η/2)) : height J r n ≤ K J ^ (-η/8) := by
  have hk : 0 < K J := by linarith [weight_gt J]
  have hh : √((r:ℝ)*n) ≤ K J ^ (1-η/4) := by
    rw [Real.sqrt_le_iff,← Real.rpow_mul_natCast hk.le]
    push_cast
    rw [show (1-η/4)*2 = 2-η/2 by ring]
    exact ⟨by positivity,hrn⟩
  unfold height
  rw [div_le_iff₀ hk]
  apply (mul_le_mul hb hh (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add hk, ← Real.rpow_add_one hk.ne']
  congr 1
  ring

theorem short_power (hk : 4 ≤ K J) (hη : 0 < η)
    (hx : (A+4)/(η/8)+3 ≤ K J) {z : ℝ} (hz : 0 ≤ z)
    (hs : z ≤ K J ^ (-η/8)) :
    z^(order J) ≤ K J ^ (-A-4)*z^2 := by
  have hk' : 1 ≤ K J := by linarith
  have ho := order_ge hk
  have he : (-η/8) * (↑(order J - 2):ℝ) ≤ -A-4 := by
    have h := (div_le_iff₀ (by positivity : 0 < η/8)).mp
      (show (A+4)/(η/8) ≤ K J-3 by linarith)
    rw [Nat.cast_sub ho]
    push_cast
    rw [show (order J:ℝ) = K J - 1 by linarith [order_eq J]]
    linarith
  calc
    _ = z^(order J - 2)*z^2 := by rw [← pow_add,Nat.sub_add_cancel ho]
    _ ≤ (K J ^ (-η/8))^(order J - 2)*z^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hs _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ K J)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk' he) (sq_nonneg _)


theorem small_terms (hk : 4 ≤ K J) (hr : 0 < r) (hn : 0 < n)
    (hη : 0 < η) (hx : (A+4)/(η/8)+3 ≤ K J)
    (hs : height J r n ≤ K J ^ (-η/8)) (m : ℕ) :
    ‖term J r n (m+1)‖ ≤ (2*π * K J ^ (-A-4)) * diff (height J r n) m := by
  have hh := height_pos (J := J) hr hn
  have h1 : height J r n ≤ 1 := hs.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hm : 1 ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
  have hk' : 0 < K J := by linarith
  have hb := short_power hk hη hx (by positivity)
    ((div_le_self hh.le hm).trans hs)
  rw [mul_assoc]
  refine (term_bound J r n (Nat.succ_pos m)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (bessel_scale hk hr hn (Nat.succ_pos m)).trans (hb.trans
    (mul_le_mul_of_nonneg_left (majorize_high hh (h1.trans hm)) (by positivity)))

theorem short (H : Inputs) (hk : 4 ≤ K J) (hr : 0 < r) (hn : 0 < n)
    (hη : 0 < η) (hx : (A+4)/(η/8)+3 ≤ K J)
    (hb : B ≤ K J ^ (η/8)) (hrn : (r:ℝ)*n ≤ K J ^ (2-η/2)) :
    |off J r n| ≤ 8*π * K J ^ (-A-4) := by
  have hs := short_height hb hrn
  have hk' : 0 < K J := by linarith
  have h := bound_by_diff (f := fun m => term J r n (m+1)) (H.formula J hk r n hr hn) (height_pos hr hn)
    (by positivity) (small_terms hk hr hn hη hx hs)
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  have h1 : height J r n ≤ 1 := hs.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num :
    (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 2*π * K J ^ (-A-4))).trans_eq
  ring

/-- Both estimates required by FirstData. We may choose a common
absolute constant, with the starting weight depending on η and A only. -/
theorem estimates (η A : ℝ) (hη : 0 < η) (hA : 0 < A) (H : Inputs) :
    ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J →
      (∀ r n : ℕ, 1 ≤ (r:ℝ) → (r:ℝ) ≤ K J → 0 < n →
        |off J r n| ≤ C * √(n:ℝ)) ∧
      (∀ r n : ℕ, 1 ≤ (r:ℝ) → 0 < n → (r:ℝ)*n ≤ K J ^ (2-η/2) →
        |off J r n| ≤ C * K J ^ (-A-4)) := by
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < η/8 by positivity)).eventually (eventually_ge_atTop B))
  let C := max 1 (max (8*π*B) (8*π))
  refine ⟨C, max k₀ ((A+4)/(η/8)+4),le_max_left _ _,?_⟩
  intro J hj
  obtain ⟨hb,hx⟩ := max_le_iff.mp hj
  have ha : 0 < (A+4)/(η/8) := by positivity
  have hk : 4 ≤ K J := by linarith
  have hk' : 0 < K J := by linarith
  constructor
  · intro r n hr hrk hn
    exact (full H hk hr hrk hn).trans (mul_le_mul_of_nonneg_right
      (show 8*π*B ≤ C from le_max_of_le_right (le_max_left _ _)) (by positivity))
  · intro r n hr hn hrn
    have hr' : 0 < r := by exact_mod_cast (show 0 < (r:ℝ) by linarith)
    exact (short H hk hr' hn hη (by linarith : (A+4)/(η/8)+3 ≤ K J)
      (h₀ _ hb) hrn).trans (mul_le_mul_of_nonneg_right
        (show 8*π ≤ C from le_max_of_le_right (le_max_right _ _)) (by positivity))

end QuadraticTwists.Arithmetic.Petersson
