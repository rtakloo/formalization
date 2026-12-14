import QuadraticTwists.Functional
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Uniform Mellin bounds in the symmetric functional equation

The contour argument of §5 of R. Takloo-Bighash, *Quadratic twists
of modular and Hilbert modular forms in a single weight*. Integer
lines allow the Gamma recurrence to replace the appeal to Stirling.
-/
noncomputable section

namespace QuadraticTwists.Arithmetic.MellinBounds
open Sieve Functional Real MeasureTheory Set Filter

def line (a t : ℝ) := (a : ℂ) + t * Complex.I

def verticalAt (a : ℝ) (F : ℂ → ℂ) :=
  ∫ t : ℝ, g (line a t) * F (line a t)

/-- The ordinary residue theorem for a Gaussian-weighted vertical
integral. Both lines are oriented upwards. Strip boundedness is
required, with no uniformity in F. -/
def Contour : Prop :=
  ∀ (a : ℝ) (F : ℂ → ℂ), a ≠ 0 →
    (∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) →
    (∃ B : ℝ, ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) →
    verticalAt 2 F - verticalAt a F = if a < 0 then F 0 else 0

structure Inputs : Prop where
  shift : Contour

/-- The vertical majorant follows from Euler's integral with complex argument. -/
theorem gamma_bound {z : ℂ} (h : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral h,Complex.GammaIntegral,Real.Gamma_eq_integral h]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

variable (J : Instance)
def base := (J.D.q:ℝ)/(2*π)
def ell := (J.F.halfWeight:ℝ)
def factor (n : ℕ) (z : ℂ) := factorAt J z / (n:ℂ)^z
def envelope (n : ℕ) (a : ℝ) :=
  (base J)^a * Real.Gamma (ell J + a) / Real.Gamma (ell J) / (n:ℝ)^a

theorem ell_pos : 0 < ell J := by unfold ell; exact_mod_cast J.F.weight_pos
theorem base_pos : 0 < base J := div_pos (by exact_mod_cast J.D.positive) (by positivity)
theorem twice_ell : K J = 2*ell J := rfl

theorem factor_form (n : ℕ) (z : ℂ) :
    factor J n z = (base J:ℂ)^z * Complex.Gamma ((ell J:ℂ)+z) /
      Complex.Gamma (ell J) / ((n:ℝ):ℂ)^z := by
  simp [factor,base,ell,factorAt]

theorem factor_zero (n : ℕ) : factor J n 0 = 1 := by
  have h : Complex.Gamma (ell J) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (ell_pos J)).ne'
  simp [factor_form,h]

theorem factor_norm {n : ℕ} (hn : 0 < n) (z : ℂ) (h : 0 < ell J + z.re) :
    ‖factor J n z‖ ≤ envelope J n z.re := by
  have hm : 0 < ((ell J:ℂ)+z).re := by simpa using h
  rw [factor_form,norm_div,norm_div,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (base_pos J),
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn),
    Complex.Gamma_ofReal,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (ell_pos J)).le]
  have hh := gamma_bound hm
  rw [Complex.add_re,Complex.ofReal_re] at hh
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (base_pos J).le _))
    (Real.Gamma_pos_of_pos (ell_pos J)).le) (by positivity)

theorem factor_diff {n : ℕ} (hn : 0 < n) (z : ℂ) (h : 0 < ell J + z.re) :
    DifferentiableAt ℂ (factor J n) z := by
  have h1 := Complex.ofReal_ne_zero.mpr (base_pos J).ne'
  have h2 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'
  have hd := Complex.differentiableAt_Gamma ((ell J:ℂ)+z) (by
    intro m hm
    have hh := congrArg Complex.re hm
    simp only [Complex.add_re,Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  simp_rw [funext (factor_form J n)]
  exact (((hi.const_cpow (Or.inl h1)).mul (hd.comp z (hi.const_add _))).div_const _).div
    (hi.const_cpow (Or.inl h2)) (Complex.cpow_ne_zero_iff.mpr (Or.inl h2))

theorem envelope_cont {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < ell J + a) :
    ContinuousAt (envelope J n) a := by
  have hp := base_pos J
  have hg := Real.differentiableAt_Gamma (s := ell J + a) (by
    intro m hm
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have ho : ContinuousAt (fun b => Real.Gamma (ell J+b)) a :=
    hg.continuousAt.comp (continuousAt_const.add continuousAt_id)
  unfold envelope
  exact ((ContinuousAt.mul (by fun_prop (disch := positivity)) ho).div_const _).div
    (by fun_prop (disch := positivity)) (by positivity)

theorem line_re (a t : ℝ) : (line a t).re = a := by simp [line]

theorem shift {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) (hp : 0 < ell J + a)
    (h : Inputs) : weightAt J n - verticalAt a (factor J n) =
      if a < 0 then (1:ℂ) else 0 := by
  have hl : ∀ x ∈ uIcc 2 a, 0 < ell J + x := by
    intro x hx
    rcases min_choice (2:ℝ) a with he|he
    · have hh := hx.1
      rw [he] at hh
      linarith [ell_pos J]
    · have hh := hx.1
      rw [he] at hh
      linarith
  have he : weightAt J n = verticalAt 2 (factor J n) := by
    simp only [weightAt,kernel,s,verticalAt,factor,line,Complex.ofReal_ofNat,mul_div_assoc]
  rw [he,← factor_zero J n]
  apply h.shift _ _ ha (fun z hz => factor_diff J hn z (hl _ hz))
  have hc : ContinuousOn (envelope J n) (uIcc 2 a) :=
    fun x hx => (envelope_cont J hn (hl _ hx)).continuousWithinAt
  obtain ⟨x,_,hu⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc
  exact ⟨envelope J n x,fun z hz => (factor_norm J hn z (hl _ hz)).trans (hu hz)⟩


def damping (t : ℝ) := exp (-(t^2))
def cost (a : ℝ) := exp (a^2) / (2*π*|a|)
def mass (a : ℝ) := cost a * ∫ t : ℝ, damping t

theorem damping_integrable : Integrable damping := by
  simpa [damping] using (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1))

theorem mass_nonneg (a : ℝ) : 0 ≤ mass a := by
  unfold mass cost
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)

theorem line_ne {a : ℝ} (ha : a ≠ 0) (t : ℝ) : line a t ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp only [line_re,Complex.zero_re] at this
  exact ha this

theorem g_bound {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ‖g (line a t)‖ ≤ cost a * damping t := by
  have hr : ((line a t)^2).re = a^2 - t^2 := by
    simp [pow_two,line,Complex.mul_re]
  have hl : |a| ≤ ‖line a t‖ := by simpa [line_re] using Complex.abs_re_le_norm (line a t)
  rw [g,norm_div,Complex.norm_exp,hr,norm_mul,norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_ofNat]
  unfold cost damping
  rw [div_mul_eq_mul_div, ← Real.exp_add,sub_eq_add_neg]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (mul_le_mul_of_nonneg_left hl (by positivity))

theorem product_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0)
    (hp : 0 < ell J+a) (t : ℝ) :
    ‖g (line a t) * factor J n (line a t)‖ ≤
      (cost a * envelope J n a) * damping t := by
  have hf := factor_norm J hn (line a t) (by simpa only [line_re] using hp)
  rw [line_re] at hf
  rw [norm_mul,mul_right_comm (cost a)]
  exact mul_le_mul (g_bound ha t) hf (norm_nonneg _)
    ((norm_nonneg _).trans (g_bound ha t))

theorem line_integrable {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0)
    (hp : 0 < ell J + a) :
    Integrable (fun t => g (line a t) * factor J n (line a t)) := by
  have hl : Continuous (line a) := by unfold line; fun_prop
  have hf : Continuous (fun t => factor J n (line a t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (factor_diff J hn _ (show 0 < ell J + (line a t).re by rwa [line_re])).continuousAt.comp
      hl.continuousAt
  have hg : Continuous (fun t => g (line a t)) := by
    unfold g
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (line_ne ha t))
  exact (damping_integrable.const_mul _).mono' (hg.mul hf).aestronglyMeasurable
    (Eventually.of_forall (product_bound J hn ha hp))

theorem integrable_kernel : Integrable (kernel J) := by
  have h := line_integrable J (n := 1) (by decide) (a := 2) (by norm_num) (by linarith [ell_pos J])
  simpa [factor,kernel,s,line] using h

theorem line_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0)
    (hp : 0 < ell J + a) :
    ‖verticalAt a (factor J n)‖ ≤ mass a * envelope J n a := by
  unfold verticalAt mass
  rw [mul_right_comm (cost a),← integral_const_mul]
  exact norm_integral_le_of_norm_le (damping_integrable.const_mul _)
    (Eventually.of_forall (product_bound J hn ha hp))


/-- Elementary replacement for the positive-line Stirling quotient. -/
theorem gamma_up {x : ℝ} (hx : 0 < x) (m : ℕ) (hm : (m:ℝ) ≤ x) :
    Real.Gamma (x+m) / Real.Gamma x ≤ (2*x)^m := by
  induction m with
  | zero => simp [(Real.Gamma_pos_of_pos hx).ne']
  | succ m ih =>
    rw [Nat.cast_succ] at hm ⊢
    rw [← add_assoc,Real.Gamma_add_one (by positivity : x + m ≠ 0),
      mul_div_assoc,pow_succ']
    exact mul_le_mul (by linarith) (ih (by linarith)) (by positivity) (by positivity)

/-- The analogous bound to the left. The restriction 2m ≤ x keeps
every Gamma argument inside the positive real axis. -/
theorem gamma_down {x : ℝ} (hx : 0 < x) (m : ℕ) (hm : 2*(m:ℝ) ≤ x) :
    Real.Gamma (x-m) / Real.Gamma x ≤ (2/x)^m := by
  induction m with
  | zero => simp [(Real.Gamma_pos_of_pos hx).ne']
  | succ m ih =>
    rw [Nat.cast_succ] at hm ⊢
    have hp : 0 < x - (m+1) := by linarith
    have hf : Real.Gamma (x - (m+1)) = Real.Gamma (x-m) / (x-(m+1)) := by
      rw [eq_div_iff hp.ne',mul_comm,← Real.Gamma_add_one hp.ne',
        show x-((m:ℝ)+1)+1 = x-m by ring]
    rw [hf,div_right_comm,pow_succ]
    have h := div_le_div_of_nonneg_right (ih (by linarith)) hp.le
    exact h.trans (by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hp hx).mpr (by linarith)) (by positivity))

theorem positive_envelope {n m : ℕ} (hn : 0 < n) (hm : (m:ℝ) ≤ ell J) :
    envelope J n m ≤ (1/(2*π))^m * (K J * J.D.q/n)^m := by
  have pb := base_pos J
  have pq : (0:ℝ) < J.D.q := by exact_mod_cast J.D.positive
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  rw [envelope,Real.rpow_natCast,Real.rpow_natCast,mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gamma_up (ell_pos J) m hm) (by positivity : 0 ≤ base J ^ m))
    (pow_nonneg pn.le m))
  rw [← mul_pow,← div_pow,← mul_pow,twice_ell,base]
  exact le_of_eq (by congr 1; ring)

theorem negative_envelope {n m : ℕ} (hn : 0 < n) (hm : 2*(m:ℝ) ≤ ell J) :
    envelope J n (-(m:ℝ)) ≤ (8*π)^m * ((n:ℝ)/(K J * J.D.q))^m := by
  have pb := base_pos J
  have pq : (0:ℝ) < J.D.q := by exact_mod_cast J.D.positive
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have px := ell_pos J
  rw [envelope,Real.rpow_neg pb.le,Real.rpow_neg pn.le,Real.rpow_natCast,Real.rpow_natCast,
      ← sub_eq_add_neg,mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gamma_down (ell_pos J) m hm) (by positivity : 0 ≤ (base J ^ m)⁻¹))
    (by positivity : 0 ≤ ((n:ℝ)^m)⁻¹))
  rw [← inv_pow,← inv_pow,← mul_pow,← div_pow,← mul_pow,twice_ell,base]
  apply le_of_eq
  congr 1
  field_simp
  ring


def upper (m : ℕ) := mass m * (1/(2*π))^m
def lower (m : ℕ) := mass (-(m:ℝ)) * (8*π)^m

theorem high_estimate {n m : ℕ} (hn : 0 < n) (mp : 0 < (m:ℝ))
    (hm : (m:ℝ) ≤ ell J) (H : Inputs) :
    |V J n| ≤ upper m * (K J*J.D.q/n)^m := by
  have hp := add_pos (ell_pos J) mp
  have he := shift J hn mp.ne' hp H
  rw [if_neg (not_lt_of_ge mp.le),sub_eq_zero] at he
  have ht := (line_bound J hn mp.ne' hp).trans (mul_le_mul_of_nonneg_left
    (positive_envelope J hn hm) (mass_nonneg _))
  unfold V
  rw [he,upper,mul_assoc]
  exact (Complex.abs_re_le_norm _).trans ht

theorem low_estimate {n m : ℕ} (hn : 0 < n) (mp : 0 < (m:ℝ))
    (hm : 2*(m:ℝ) ≤ ell J) (H : Inputs) :
    |V J n - 1| ≤ lower m * ((n:ℝ)/(K J*J.D.q))^m := by
  have hp : 0 < ell J + -(m:ℝ) := by linarith
  have he := shift J hn (neg_ne_zero.mpr mp.ne') hp H
  rw [if_pos (neg_neg_of_pos mp),sub_eq_iff_eq_add] at he
  have ht := (line_bound J hn (neg_ne_zero.mpr mp.ne') hp).trans (mul_le_mul_of_nonneg_left
    (negative_envelope J hn hm) (mass_nonneg _))
  unfold V
  rw [he,Complex.add_re,Complex.one_re,add_sub_cancel_left,lower,mul_assoc]
  exact (Complex.abs_re_le_norm _).trans ht

theorem choose_side {u d y t M : ℝ} {m : ℕ} (hm : M+2 ≤ (m:ℝ)) (pm : 0 < M)
    (pt : 0 < t) (pu : 0 ≤ u) (pd : 0 ≤ d)
    (a : |y| ≤ u*t^m) (b : |y-1| ≤ d*(1/t)^m) :
    |y| ≤ 1+u+d ∧ |y| ≤ (1+u+d)*t^M*t^2 ∧ |y-1| ≤ (1+u+d)*(1/t)^M := by
  have h0 : 0 ≤ 1+u+d := by linarith
  have ht : 0 < 1/t := by positivity
  have h₁ : |y| ≤ |y-1|+1 := by
    simpa only [sub_add_cancel,abs_one] using abs_add_le (y-1) 1
  have h₂ : |y-1| ≤ |y|+1 := by simpa using abs_sub y 1
  rw [mul_assoc, ← Real.rpow_two,← Real.rpow_add pt]
  rcases le_total t 1 with hr|hr
  · have ha : |y| ≤ u := a.trans (mul_le_of_le_one_right pu (pow_le_one₀ pt.le hr))
    have hpow : t^m ≤ t^(M+2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge pt hr hm
    exact ⟨by linarith, a.trans (mul_le_mul (by linarith) hpow (by positivity) h0),
      h₂.trans ((show |y|+1 ≤ 1+u+d by linarith).trans
        (le_mul_of_one_le_right h0 (Real.one_le_rpow ((one_le_div pt).mpr hr) pm.le)))⟩
  · have h1 := (div_le_one pt).mpr hr
    have hb : |y-1| ≤ d := b.trans (mul_le_of_le_one_right pd (pow_le_one₀ ht.le h1))
    have hpow : (1/t)^m ≤ (1/t)^M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith)
    have hl : |y| ≤ 1+u+d := by linarith
    exact ⟨hl,hl.trans (le_mul_of_one_le_right h0 (Real.one_le_rpow hr (by linarith))),
      b.trans (mul_le_mul (by linarith) hpow (by positivity) h0)⟩

/-- The three j=0 bounds needed in the first moment, with a single
constant and weight threshold independent of q and n. -/
theorem estimates (M : ℝ) (hm : 2 < M) (H : Inputs) :
    ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J →
      Integrable (kernel J) ∧
      (∀ n : ℕ, 0 < n → |V J n| ≤ C) ∧
      (∀ n : ℕ, 0 < n → |V J n| ≤ C * ((K J*J.D.q)/n) ^ M * ((K J*J.D.q)/n)^2) ∧
      (∀ n : ℕ, 0 < n → |V J n - 1| ≤ C * ((n:ℝ)/(K J*J.D.q)) ^ M) := by
  obtain ⟨m,h⟩ := exists_nat_gt (M+2)
  have mp : 0 < (m:ℝ) := by linarith
  have hu : 0 ≤ upper m := mul_nonneg (mass_nonneg _) (by positivity)
  have hd : 0 ≤ lower m := mul_nonneg (mass_nonneg _) (by positivity)
  refine ⟨1+upper m+lower m,4*m,by linarith,?_⟩
  intro J hJ
  have pK : 0 < K J := by linarith [weight_gt J]
  have pq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have he : 2*(m:ℝ) ≤ ell J := by rw [twice_ell] at hJ; linarith
  have hp (n : ℕ) (hn : 0 < n) := choose_side h.le (by linarith : 0 < M)
    (show 0 < K J*J.D.q/n by positivity) hu hd
    (high_estimate J hn mp (by linarith) H)
    (by rw [one_div,inv_div];exact low_estimate J hn mp he H)
  refine ⟨integrable_kernel J, fun n hn => (hp n hn).1,fun n hn => (hp n hn).2.1,?_⟩
  intro n hn
  simpa only [one_div,inv_div] using (hp n hn).2.2


open ComplexConjugate

theorem factor_conj (n : ℕ) (z : ℂ) :
    conj (factor J n z) = factor J n (conj z) := by
  have e (a : ℝ) (ha : 0 ≤ a) : conj ((a:ℂ)^z) = (a:ℂ)^(conj z) := by
    rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg ha]; exact Real.pi_ne_zero.symm),
      Complex.conj_ofReal]
  rw [factor_form,factor_form]
  simp only [map_div₀,map_mul,← Complex.Gamma_conj,map_add,Complex.conj_ofReal,
    e _ (base_pos J).le,e _ (Nat.cast_nonneg n)]

theorem real_weight (n : ℕ) : (V J n : ℂ) = weightAt J n := by
  apply Complex.conj_eq_iff_re.mp
  have h : weightAt J n = ∫ t : ℝ, g (s t) * factor J n (s t) := by
    simp only [weightAt,kernel,factor,mul_div_assoc]
  rw [h,← integral_conj]
  have hs (t : ℝ) : conj (s t) = s (-t) := by simp [s,map_ofNat]
  have hg (z : ℂ) : conj (g z) = g (conj z) := by
    simp [g,← Complex.exp_conj,map_ofNat]
  simp_rw [map_mul,hg,factor_conj,hs]
  exact integral_neg_eq_self (fun t => g (s t) * factor J n (s t)) _


/-- The test needed to combine the two contour estimates in the
usual decay form for every real exponent. -/
theorem smooth_cost {M t y u d : ℝ} {m : ℕ} (pm : 0 < M)
    (hm : M ≤ (m:ℝ)) (pt : 0 < t) (pu : 0 ≤ u) (pd : 0 ≤ d)
    (a : |y| ≤ u*(1/t)^m) (b : |y-1| ≤ d*t^m) :
    |y| ≤ ((1+u+d)*2^M)*(1+t)^(-M) ∧ |y-1| ≤ (1+u+d)*t^M := by
  have h0 : 0 ≤ 1+u+d := by linarith
  have ht : 0 < 1/t := by positivity
  have h₁ : |y| ≤ |y-1|+1 := by
    simpa only [sub_add_cancel,abs_one] using abs_add_le (y-1) 1
  have h₂ : |y-1| ≤ |y|+1 := by simpa using abs_sub y 1
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_eq_mul_one_div,
      mul_assoc,← div_eq_mul_one_div,← Real.div_rpow (by norm_num) (by positivity)]
  rcases le_total t 1 with hr|hr
  · have hb : |y-1| ≤ d := b.trans (mul_le_of_le_one_right pd (pow_le_one₀ pt.le hr))
    have hpow : t^m ≤ t^M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge pt hr hm
    have hle : (1:ℝ) ≤ 2/(1+t) := (one_le_div (by positivity)).mpr (by linarith)
    exact ⟨(show |y| ≤ 1+u+d by linarith).trans (le_mul_of_one_le_right h0
      (Real.one_le_rpow hle pm.le)),b.trans (mul_le_mul (by linarith) hpow (by positivity) h0)⟩
  · have h1 := (div_le_one pt).mpr hr
    have ha : |y| ≤ u := a.trans (mul_le_of_le_one_right pu (pow_le_one₀ ht.le h1))
    have hpow : (1/t)^m ≤ (2/(1+t))^M := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_ge ht h1 hm).trans (Real.rpow_le_rpow ht.le
        ((div_le_div_iff₀ pt (by positivity)).mpr (by linarith)) pm.le)
    exact ⟨a.trans (mul_le_mul (by linarith) hpow (by positivity) h0),
      (show |y-1| ≤ 1+u+d by linarith).trans (le_mul_of_one_le_right h0 (Real.one_le_rpow hr pm.le))⟩

theorem smooth (M : ℝ) (hm : 0 < M) (H : Inputs) :
    ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ n : ℕ, 0 < n →
      |V J n| ≤ C * (1+(n:ℝ)/(K J*J.D.q)) ^ (-M) ∧
      |V J n - 1| ≤ C * ((n:ℝ)/(K J*J.D.q)) ^ M := by
  obtain ⟨m,h⟩ := exists_nat_gt M
  have mp := hm.trans h
  have hu : 0 ≤ upper m := mul_nonneg (mass_nonneg _) (by positivity)
  have hd : 0 ≤ lower m := mul_nonneg (mass_nonneg _) (by positivity)
  have hc : 1 ≤ 1+upper m+lower m := by linarith
  have ht := le_mul_of_one_le_right (zero_le_one.trans hc)
    (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hm.le)
  refine ⟨(1+upper m+lower m)*2^M,4*m,hc.trans ht,?_⟩
  intro J hJ n hn
  have pK : 0 < K J := by linarith [weight_gt J]
  have pq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have he : 2*(m:ℝ) ≤ ell J := by rw [twice_ell] at hJ; linarith
  have hp := smooth_cost hm h.le (show 0 < (n:ℝ)/(K J*J.D.q) by positivity) hu hd
    (y := V J n) (by rw [one_div,inv_div];exact high_estimate J hn mp (by linarith) H)
    (low_estimate J hn mp he H)
  exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right ht (by positivity))⟩


/-- Majorant for the jth polynomial multiplier on a vertical line. -/
def polynomialMajorant (a : ℝ) (j : ℕ) (t : ℝ) :=
  (2^j * (|a|^j + |t|^j)) * damping t

theorem polynomial_integrable (a : ℝ) (j : ℕ) :
    Integrable (polynomialMajorant a j) := by
  have hi : Integrable (fun t : ℝ => |t|^j * damping t) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := j) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) j])).norm
    simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _),
      neg_mul,one_mul] at h
    exact h
  have h := ((damping_integrable.const_mul (|a|^j)).add hi).const_mul ((2:ℝ)^j)
  unfold polynomialMajorant
  simpa only [Pi.add_apply,add_mul,mul_assoc] using h

theorem polynomial_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0)
    (hp : 0 < ell J + a) (j : ℕ) (t : ℝ) :
    ‖(-line a t)^j * (g (line a t) * factor J n (line a t))‖ ≤
      (cost a * envelope J n a) * polynomialMajorant a j t := by
  have hl : ‖line a t‖ ≤ |a|+|t| := by
    unfold line
    apply (norm_add_le _ _).trans
    simp
  have hu : ‖line a t‖^j ≤ 2^j * (|a|^j + |t|^j) := by
    rcases le_total |t| |a| with e|e
    · have h := pow_le_pow_left₀ (norm_nonneg _) (hl.trans (show |a|+|t| ≤ 2*|a| by linarith)) j
      rw [mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (pow_nonneg (abs_nonneg _) _)) (by positivity))
    · have h := pow_le_pow_left₀ (norm_nonneg _) (hl.trans (show |a|+|t| ≤ 2*|t| by linarith)) j
      rw [mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (pow_nonneg (abs_nonneg _) _)) (by positivity))
  rw [norm_mul,norm_pow,norm_neg,polynomialMajorant]
  exact (mul_le_mul hu (product_bound J hn ha hp t) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- Every logarithmic-derivative multiplier is integrable on any
nonzero vertical line to the right of the first Gamma pole. -/
theorem polynomial_line {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0)
    (hp : 0 < ell J+a) (j : ℕ) :
    Integrable (fun t => (-line a t)^j * (g (line a t) * factor J n (line a t))) ∧
    ‖∫ t : ℝ, (-line a t)^j * (g (line a t) * factor J n (line a t))‖ ≤
      (cost a * envelope J n a) * ∫ t : ℝ, polynomialMajorant a j t := by
  have hb := Eventually.of_forall (f := ae (volume : Measure ℝ)) (polynomial_bound J hn ha hp j)
  have hm := (polynomial_integrable a j).const_mul (cost a * envelope J n a)
  constructor
  · have hc : Continuous (fun t : ℝ => (-line a t)^j) := by unfold line; fun_prop
    exact hm.mono' (hc.aestronglyMeasurable.mul (line_integrable J hn ha hp).aestronglyMeasurable) hb
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le hm hb

end QuadraticTwists.Arithmetic.MellinBounds

