import QuadraticTwists.MellinBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Logarithmic derivatives on the full positive real axis (§5)

First shift the undecorated contour. Differentiate the equality in
logarithmic coordinates, on each fixed line, to avoid introducing a
separate contour assumption for polynomial multipliers.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.SmoothMellin
open Sieve Functional MellinBounds Real Set Filter MeasureTheory Topology

variable (J : Instance)

def raw (a : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (-line a t)^j * (g (line a t) * factor J 1 (line a t))

def scaled (a : ℝ) (j : ℕ) (u t : ℝ) : ℂ :=
  raw J a j t * Complex.exp (-line a t * u)

def moment (a : ℝ) (j : ℕ) (u : ℝ) := ∫ t : ℝ, scaled J a j u t

def profile (a : ℝ) (x : ℝ) := (moment J a 0 (Real.log x)).re
def weight := profile J 2

def E (f : ℝ → ℝ) (x : ℝ) := x * deriv f x

def massAt (a : ℝ) (j : ℕ) := cost a * ∫ t : ℝ, polynomialMajorant a j t

theorem massAt_nonneg (a : ℝ) (j : ℕ) : 0 ≤ massAt a j := by
  unfold massAt cost
  apply mul_nonneg (by positivity)
  exact integral_nonneg fun t => by unfold polynomialMajorant damping;positivity

variable {a u x : ℝ}

theorem scaled_norm (a : ℝ) (j : ℕ) (u t : ℝ) :
    ‖scaled J a j u t‖ = ‖raw J a j t‖ * Real.exp (-a*u) := by
  rw [scaled,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,line_re]

theorem raw_int (ha : a ≠ 0) (hp : 0 < ell J+a) (j : ℕ) :
    Integrable (raw J a j) :=
  (polynomial_line J (by decide : 0 < 1) ha hp j).1

theorem scaled_int (ha : a ≠ 0) (hp : 0 < ell J+a) (j : ℕ) (u : ℝ) :
    Integrable (scaled J a j u) := by
  apply ((raw_int J ha hp j).norm.mul_const (Real.exp (-a*u))).mono'
  · have hc : Continuous (fun t => Complex.exp (-line a t * u)) := by unfold line;fun_prop
    exact (raw_int J ha hp j).aestronglyMeasurable.mul hc.aestronglyMeasurable
  · exact Eventually.of_forall fun t => (scaled_norm J a j u t).le

theorem scaled_diff (a : ℝ) (j : ℕ) (u t : ℝ) :
    HasDerivAt (fun v => scaled J a j v t) (scaled J a (j+1) u t) u := by
  have h := ((((hasDerivAt_id' u).ofReal_comp).const_mul (-line a t)).cexp).const_mul (raw J a j t)
  convert h using 1
  simp only [scaled,raw,pow_succ,Complex.ofReal_one]
  ring

/-- The local majorant for the (j+1)st multiplier is its unscaled norm
times a constant, uniformly for the log parameter in a unit ball. -/
theorem moment_diff (ha : a ≠ 0) (hp : 0 < ell J+a) (j : ℕ) (u : ℝ) :
    HasDerivAt (moment J a j) (moment J a (j+1) u) u := by
  have h (t v : ℝ) (hv : v ∈ Metric.ball u 1) :
      ‖scaled J a (j+1) v t‖ ≤ ‖raw J a (j+1) t‖ * Real.exp (-a*u+|a|) := by
    rw [scaled_norm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [Metric.mem_ball,Real.dist_eq] at hv
    have he : -a*(v-u) ≤ |a| := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) hv.le
    linarith only [he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := scaled J a j) (F' := scaled J a (j+1)) (x₀ := u)
    (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun v => (scaled_int J ha hp j v).aestronglyMeasurable)
    (scaled_int J ha hp j u) (scaled_int J ha hp (j+1) u).aestronglyMeasurable
    (Eventually.of_forall h)
    ((raw_int J ha hp (j+1)).norm.mul_const (Real.exp (-a*u+|a|)))
    (Eventually.of_forall fun t v _ => scaled_diff J a j v t)).2

theorem profile_diff (ha : a ≠ 0) (hp : 0 < ell J+a) (j : ℕ) (hx : 0 < x) :
    HasDerivAt (fun y => (moment J a j (Real.log y)).re)
      ((moment J a (j+1) (Real.log x)).re * x⁻¹) x := by
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Real.log x) (moment_diff J ha hp j (Real.log x))
  exact he.comp x (Real.hasDerivAt_log hx.ne')

theorem iterated (ha : a ≠ 0) (hp : 0 < ell J+a) (j : ℕ) (hx : 0 < x) :
    E^[j] (profile J a) x = (moment J a j (Real.log x)).re := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have he : E^[j] (profile J a) =ᶠ[𝓝 x] (fun y => (moment J a j (Real.log y)).re) :=
      (lt_mem_nhds hx).mono fun y hy => ih hy
    rw [Function.iterate_succ_apply',E,he.deriv_eq,(profile_diff J ha hp j hx).deriv]
    field_simp

/-- The factor after inserting the positive real parameter x. -/
def aux (x : ℝ) (z : ℂ) := factor J 1 z * Complex.exp (-z*Real.log x)

theorem zeroth (a : ℝ) (x : ℝ) : moment J a 0 (Real.log x) = verticalAt a (aux J x) := by
  simp only [moment,scaled,raw,verticalAt,aux,pow_zero,one_mul,mul_assoc]

theorem aux_diff (x : ℝ) (z : ℂ) (h : 0 < ell J + z.re) :
    DifferentiableAt ℂ (aux J x) z := by
  unfold aux
  exact (factor_diff J (n := 1) (by decide) z h).mul (by fun_prop)

theorem aux_bound (x : ℝ) (z : ℂ) (h : 0 < ell J + z.re) :
    ‖aux J x z‖ ≤ MellinBounds.envelope J 1 z.re * Real.exp (-z.re*Real.log x) := by
  rw [aux,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (factor_norm J (n := 1) (by decide) z h) (by positivity)

/-- The shift identity as a function identity. The auxiliary profiles use
Real.log on all ℝ, which makes this identity global. Only x>0 is used
when interpreting the Mellin kernel and its derivatives. -/
theorem move (H : MellinBounds.Inputs) (ha : a ≠ 0) (hp : 0 < ell J+a) :
    (fun x => weight J x - (if a < 0 then 1 else 0)) = profile J a := by
  have hl : ∀ b ∈ uIcc 2 a, 0 < ell J + b := by
    intro b hb
    have he := hb.1
    rcases min_choice (2:ℝ) a with h|h
    · rw [h] at he; linarith [ell_pos J]
    · rw [h] at he; linarith
  funext x
  have hc : ContinuousOn (fun b => MellinBounds.envelope J 1 b * Real.exp (-b*Real.log x))
      (uIcc 2 a) := by
    intro b hb
    exact ((envelope_cont J (by decide : 0 < 1) (hl _ hb)).mul
      (show ContinuousAt (fun b => Real.exp (-b*Real.log x)) b by fun_prop)).continuousWithinAt
  obtain ⟨b,_,hu⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc
  have he := H.shift a (aux J x) ha (fun z hz => aux_diff J x z (hl _ hz))
    ⟨_,fun z hz => (aux_bound J x z (hl _ hz)).trans (hu hz)⟩
  have hf : aux J x 0 = 1 := by simp [aux, factor_zero]
  rw [hf] at he
  unfold weight profile
  rw [zeroth,zeroth]
  have h' := congrArg Complex.re he
  split_ifs at h' ⊢ <;> simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at h' <;>
    linarith only [h']

theorem right_profile (H : MellinBounds.Inputs) (ha : 0 < a) :
    weight J = profile J a := by
  simpa [not_lt_of_ge ha.le] using move J H ha.ne' (add_pos (ell_pos J) ha)

theorem left_profile (H : MellinBounds.Inputs) (ha : a < 0) (hp : 0 < ell J+a) :
    (fun x => weight J x - 1) = profile J a := by
  simpa [ha] using move J H ha.ne hp

theorem moment_bound (ha : a ≠ 0) (hp : 0 < ell J + a) (j : ℕ) (u : ℝ) :
    ‖moment J a j u‖ ≤ massAt a j * MellinBounds.envelope J 1 a * Real.exp (-a*u) := by
  have hb : ∀ t : ℝ, ‖scaled J a j u t‖ ≤
      (cost a * MellinBounds.envelope J 1 a * Real.exp (-a*u)) * polynomialMajorant a j t := by
    intro t
    rw [scaled_norm,mul_right_comm (cost a * MellinBounds.envelope J 1 a)]
    exact mul_le_mul_of_nonneg_right (polynomial_bound J (by decide : 0 < 1) ha hp j t)
      (Real.exp_pos _).le
  have he := norm_integral_le_of_norm_le
    ((polynomial_integrable a j).const_mul _) (Eventually.of_forall hb)
  rw [integral_const_mul] at he
  exact he.trans_eq (by unfold massAt; ring)

theorem profile_bound (ha : a ≠ 0) (hp : 0 < ell J + a) (j : ℕ) (hx : 0 < x) :
    |E^[j] (profile J a) x| ≤ massAt a j * MellinBounds.envelope J 1 a * x^(-a) := by
  rw [iterated J ha hp j hx,Real.rpow_def_of_pos hx,mul_comm (Real.log x)]
  exact (Complex.abs_re_le_norm _).trans (moment_bound J ha hp j _)

def upperAt (j m : ℕ) := massAt m j * (1/(2*π))^m
def lowerAt (j m : ℕ) := massAt (-(m:ℝ)) j * (8*π)^m

theorem high (H : MellinBounds.Inputs) (j : ℕ) {m : ℕ} (mp : 0 < (m:ℝ))
    (hm : (m:ℝ) ≤ ell J) (hx : 0 < x) :
    |E^[j] (weight J) x| ≤ upperAt j m * (K J * J.D.q / x)^m := by
  rw [right_profile J H mp]
  apply (profile_bound J mp.ne' (add_pos (ell_pos J) mp) j hx).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (positive_envelope J (by decide : 0 < 1) hm) (massAt_nonneg _ _)) (by positivity)).trans_eq
  rw [Real.rpow_neg hx.le,Real.rpow_natCast,Nat.cast_one,div_one,upperAt,div_pow]
  ring

theorem low (H : MellinBounds.Inputs) (j : ℕ) {m : ℕ} (mp : 0 < (m:ℝ))
    (hm : 2*(m:ℝ) ≤ ell J) (hx : 0 < x) :
    |E^[j] (fun y => weight J y-1) x| ≤ lowerAt j m * (x/(K J * J.D.q))^m := by
  have hp : 0 < ell J + -(m:ℝ) := by linarith
  rw [left_profile J H (neg_neg_of_pos mp) hp]
  apply (profile_bound J (neg_ne_zero.mpr mp.ne') hp j hx).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (negative_envelope J (by decide : 0 < 1) hm) (massAt_nonneg _ _)) (by positivity)).trans_eq
  rw [neg_neg,Real.rpow_natCast,Nat.cast_one,lowerAt,div_pow,div_pow]
  ring

theorem paired_cost {M t y z u d : ℝ} {m : ℕ} (pm : 0 < M)
    (hm : M ≤ (m:ℝ)) (pt : 0 < t) (pu : 0 ≤ u) (pd : 0 ≤ d)
    (a : |y| ≤ u*(1/t)^m) (b : |z| ≤ d*t^m)
    (h₁ : |y| ≤ |z|+1) (h₂ : |z| ≤ |y|+1) :
    |y| ≤ ((1+u+d)*2^M)*(1+t)^(-M) ∧ |z| ≤ (1+u+d)*t^M := by
  have h0 : 0 ≤ 1+u+d := by linarith
  have ht : 0 < 1/t := by positivity
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_eq_mul_one_div,
      mul_assoc,← div_eq_mul_one_div,← Real.div_rpow (by norm_num) (by positivity)]
  rcases le_total t 1 with hr|hr
  · have hb : |z| ≤ d := b.trans (mul_le_of_le_one_right pd (pow_le_one₀ pt.le hr))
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
      (show |z| ≤ 1+u+d by linarith).trans (le_mul_of_one_le_right h0 (Real.one_le_rpow hr pm.le))⟩


theorem paired (j : ℕ) (x : ℝ) :
    |E^[j] (weight J) x| ≤ |E^[j] (fun y => weight J y - 1) x|+1 ∧
    |E^[j] (fun y => weight J y - 1) x| ≤ |E^[j] (weight J) x|+1 := by
  cases j with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact ⟨by simpa only [sub_add_cancel,abs_one] using abs_add_le (weight J x-1) 1,
      by simpa using abs_sub (weight J x) 1⟩
  | succ j =>
    have h : E (fun y => weight J y - 1) = E (weight J) := by
      funext u
      simp [E,deriv_sub_const]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h]
    simp

/-- The two simultaneous bounds of §5, with one threshold and one
constant uniform in real x>0 and all characters and weights. -/
theorem estimates (j : ℕ) (A : ℝ) (ha : 0 < A) (H : MellinBounds.Inputs) :
    ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ x : ℝ, 0 < x →
      |E^[j] (weight J) x| ≤ C * (1 + x/(K J * J.D.q))^(-A) ∧
      |E^[j] (fun y => weight J y - 1) x| ≤ C * (x/(K J * J.D.q))^A := by
  obtain ⟨m,h⟩ := exists_nat_gt A
  have mp := ha.trans h
  have hu : 0 ≤ upperAt j m := mul_nonneg (massAt_nonneg _ _) (by positivity)
  have hd : 0 ≤ lowerAt j m := mul_nonneg (massAt_nonneg _ _) (by positivity)
  have hc : 1 ≤ 1 + upperAt j m + lowerAt j m := by linarith
  have ht := le_mul_of_one_le_right (zero_le_one.trans hc)
    (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ha.le)
  refine ⟨(1+upperAt j m+lowerAt j m)*2^A,4*m,hc.trans ht,?_⟩
  intro J hJ x hx
  have pK : 0 < K J := by linarith [weight_gt J]
  have pq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have he : 2*(m:ℝ) ≤ ell J := by rw [twice_ell] at hJ; linarith
  have hp := paired_cost ha h.le (show 0 < x/(K J*J.D.q) by positivity) hu hd
    (y := E^[j] (weight J) x)
    (by rw [one_div,inv_div];exact high J H j mp (by linarith) hx)
    (low J H j mp he hx) (paired J j x).1 (paired J j x).2
  exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right ht (by positivity))⟩


open scoped ContDiff

theorem smooth_profile (ha : a ≠ 0) (hp : 0 < ell J+a) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun x => (moment J a j (Real.log x)).re) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (profile_diff J ha hp j hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (profile_diff J ha hp j hx).differentiableAt.differentiableWithinAt,
      fun he => ?_,?_⟩
    · simp at he
    · have hi : ContDiffOn ℝ n (fun x : ℝ => x⁻¹) (Ioi 0) :=
        contDiffOn_id.inv (fun _ hx => ne_of_gt hx)
      exact ((ih (j+1)).mul hi).congr fun x hx => (profile_diff J ha hp j hx).deriv

theorem smooth_weight : ContDiffOn ℝ ∞ (weight J) (Ioi 0) :=
  smooth_profile J (by norm_num : (2:ℝ) ≠ 0) (by linarith [ell_pos J]) 0

open ComplexConjugate

theorem moment_real (a : ℝ) (j : ℕ) (u : ℝ) :
    ((moment J a j u).re:ℂ) = moment J a j u := by
  apply Complex.conj_eq_iff_re.mp
  rw [moment,← integral_conj]
  have hl (t : ℝ) : conj (line a t) = line a (-t) := by simp [line]
  have hg (z : ℂ) : conj (g z) = g (conj z) := by simp [g,← Complex.exp_conj,map_ofNat]
  have hc (t : ℝ) : conj (scaled J a j u t) = scaled J a j u (-t) := by
    simp only [scaled,raw,map_mul,map_pow,map_neg,hg,MellinBounds.factor_conj,
      ← Complex.exp_conj,hl,Complex.conj_ofReal]
  simp_rw [hc]
  exact integral_neg_eq_self (scaled J a j u) _


/-- Exact agreement of every iterated logarithmic derivative with the
polynomially weighted complex Mellin integral. -/
theorem derivative_integral (j : ℕ) (hx : 0 < x) :
    (E^[j] (weight J) x : ℂ) =
      ∫ t : ℝ, (-s t)^j * kernel J t / (x:ℂ)^s t := by
  have h (z : ℂ) : Complex.exp (-z * (Real.log x:ℂ)) = ((x:ℂ)^z)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.ofReal_log hx.le,neg_mul,mul_comm,Complex.exp_neg]
  unfold weight
  rw [iterated J (by norm_num : (2:ℝ) ≠ 0) (by linarith [ell_pos J]) j hx,moment_real]
  simp only [moment,scaled,raw,h,MellinBounds.factor]
  simp [line,s,kernel,div_eq_mul_inv,mul_assoc]

theorem as_integral (hx : 0 < x) :
    (weight J x : ℂ) = ∫ t : ℝ, kernel J t / (x:ℂ)^s t := by
  simpa using derivative_integral J 0 hx

theorem weight_def (hx : 0 < x) :
    weight J x = (∫ t : ℝ, kernel J t / (x:ℂ)^s t).re := by
  rw [← as_integral J hx]; rfl

theorem weight_nat {n : ℕ} (hn : 0 < n) : weight J n = V J n := by
  simpa [V,weightAt] using weight_def J (Nat.cast_pos.mpr hn : (0:ℝ) < n)

/-- Every Euler derivative is differentiable on the positive axis. -/
theorem E_diff (j : ℕ) (hx : 0 < x) :
    DifferentiableAt ℝ (E^[j] (weight J)) x := by
  have h : E^[j] (weight J) =ᶠ[𝓝 x] (fun y => (moment J 2 j (Real.log y)).re) :=
    (lt_mem_nhds hx).mono fun _ hy => iterated J (by norm_num : (2:ℝ) ≠ 0)
      (by linarith [ell_pos J]) j hy
  exact ((profile_diff J (by norm_num : (2:ℝ) ≠ 0)
    (by linarith [ell_pos J]) j hx).congr_of_eventuallyEq h).differentiableAt

/-- The angular amplitudes in §§5–6 involve x exp(±z). -/
theorem exp_profile (j : ℕ) (hx : 0 < x) (b z : ℝ) :
    deriv^[j] (fun t : ℝ => weight J (x*exp (b*t))) z =
      b^j * E^[j] (weight J) (x*exp (b*z)) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',funext ih,Function.iterate_succ_apply']
    have hv := (((hasDerivAt_id' z).const_mul b).exp).const_mul x
    have he := ((E_diff J j (mul_pos hx (exp_pos (b*z)))).hasDerivAt.comp z hv).const_mul (b^j)
    change deriv (fun t : ℝ => b^j * ((E^[j] (weight J)) ∘
      (fun u : ℝ => x * exp (b*u))) t) z = _
    rw [he.deriv,E,pow_succ]
    ring

theorem exp_bound (j : ℕ) (A : ℝ) (ha : 0 < A) (H : MellinBounds.Inputs) :
    ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ x : ℝ, 0 < x →
      ∀ b : ℝ, |b| ≤ 1 → ∀ z : ℝ,
      |deriv^[j] (fun t : ℝ => weight J (x*exp (b*t))) z| ≤ C := by
  obtain ⟨C,K₀,hc,h⟩ := estimates j A ha H
  refine ⟨C,K₀,hc,?_⟩
  intro J hJ x hx b hb z
  have pq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have pk : 0 < K J := by linarith [weight_gt J]
  rw [exp_profile J j hx,abs_mul,abs_pow]
  apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hb)).trans
  apply (h J hJ _ (mul_pos hx (exp_pos (b*z)))).1.trans
  apply mul_le_of_le_one_right (by linarith)
  rw [Real.rpow_neg (by positivity),inv_le_one₀ (by positivity)]
  exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) ha.le

end QuadraticTwists.Arithmetic.SmoothMellin

