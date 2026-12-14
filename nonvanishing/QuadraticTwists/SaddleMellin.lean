import QuadraticTwists.SaddleSum
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod

/-! # Separation of the saddle weights in §6
All factors depending on a divisor or on u are explicit, with a common
integrable density independent of those data.
-/
noncomputable section
namespace QuadraticTwists.SaddleMellin
open Arithmetic Arithmetic.MellinBounds Arithmetic.SmoothMellin
open SaddleSum Real MeasureTheory Set

def basePoint (ν : ℝ) (Q : ℕ) := ν * Q / (4*π)
def A (t : Triple) : ℝ := t.2.1.natAbs
def B (t : Triple) : ℝ := t.2.2.natAbs
def D (Z : ℕ) (t : Triple) : ℝ := ↑(y Z t / t.1 : ℕ)
def power (x : ℝ) (s : ℂ) := Complex.exp (s * Real.log x)
def left (a b : ℝ) (s t : ℂ) := power (a/b) ((s-t)/2)
def right (c d : ℝ) (s t : ℂ) := power (d/c) ((s+t)/2)
def insertion (u : ℕ) (s : ℂ) := power u (-s)

def scalar (J : Instance) (ν : ℝ) (Q : ℕ) (h : ℝ) :=
  scaled J h 0 (Real.log (basePoint ν Q))

def density (J L : Instance) (ν : ℝ) (Q : ℕ) (h : ℝ) (r : ℝ × ℝ) :=
  scalar J ν Q h r.1 * scalar L ν Q h r.2

def separated (J L : Instance) (ν : ℝ) (u Q Z : ℕ) (p : Triple) (h : ℝ) (r : ℝ × ℝ) :=
  let s := line h r.1
  let t := line h r.2
  density J L ν Q h r * insertion u s * left (A p) (B p) s t * right p.1 (D Z p) s t

variable {ν h : ℝ} {u Q Z : ℕ} {p : Triple}

theorem power_eq {x : ℝ} (hx : 0 < x) (s : ℂ) : power x s = (x:ℂ)^s := by
  rw [power,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le,mul_comm]

theorem power_norm {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖power x s‖ = x ^ s.re := by
  rw [power_eq hx,Complex.norm_cpow_eq_rpow_re_of_pos hx]

theorem A_pos (hp : Candidate Z p) : 0 < A p :=
  Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right (x_pos hp))
theorem B_pos (hp : Candidate Z p) : 0 < B p :=
  Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left (x_pos hp))
theorem D_pos (hp : Candidate Z p) : 0 < D Z p :=
  Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (y_pos hp) hp.2.2.2) hp.1)

theorem split_y (hp : Candidate Z p) : (y Z p : ℝ) = p.1 * D Z p := by
  rw [D,← Nat.cast_mul,Nat.mul_div_cancel' hp.2.2.2]

theorem ratios (hp : Candidate Z p) :
    (p.2.2:ℝ)/p.2.1 = B p / A p ∧ (p.2.1:ℝ)/p.2.2 = A p / B p := by
  have h : 0 < (p.2.1:ℝ)*p.2.2 := by exact_mod_cast hp.2.1
  unfold A B
  rw [Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs,← abs_div,← abs_div]
  rcases mul_pos_iff.mp h with h|h
  · exact ⟨(abs_of_pos (div_pos h.2 h.1)).symm,(abs_of_pos (div_pos h.1 h.2)).symm⟩
  · exact ⟨(abs_of_pos (div_pos_of_neg_of_neg h.2 h.1)).symm,
      (abs_of_pos (div_pos_of_neg_of_neg h.1 h.2)).symm⟩

theorem saddle_log (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p) (hu : 0 < u) :
    log (u * mStar ν Q Z p) =
      log (basePoint ν Q) + log u - log (A p / B p)/2 - log (D Z p / p.1)/2 ∧
    log (nStar ν Q Z p) =
      log (basePoint ν Q) + log (A p / B p)/2 - log (D Z p / p.1)/2 := by
  have hc : 0 < (p.1:ℝ) := Nat.cast_pos.mpr hp.1
  have ha := A_pos hp
  have hb := B_pos hp
  have hd := D_pos hp
  rw [mStar,nStar,basePoint,(ratios hp).1,(ratios hp).2,split_y hp]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_sqrt]
  constructor <;> ring

theorem split_exp (s t : ℂ) (k x y a b w : ℝ)
    (hx : x = k + w - a/2 - b/2) (hy : y = k + a/2 - b/2) :
    Complex.exp (-s*x) * Complex.exp (-t*y) =
      Complex.exp (-s*k) * Complex.exp (-t*k) * Complex.exp (-s*w) *
        Complex.exp ((s-t)/2*a) * Complex.exp ((s+t)/2*b) := by
  subst x y
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem separated_eq (J L : Instance) (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (h : ℝ) (r : ℝ × ℝ) :
    separated J L ν u Q Z p h r =
      scaled J h 0 (log (u * mStar ν Q Z p)) r.1 * scaled L h 0 (log (nStar ν Q Z p)) r.2 := by
  obtain ⟨hx,hy⟩ := saddle_log hn hq hp hu
  unfold separated density scalar insertion left right power scaled
  dsimp only
  rw [mul_mul_mul_comm (raw J _ _ _) _ (raw L _ _ _) _,
    mul_mul_mul_comm (raw J _ _ _) _ (raw L _ _ _) _,
    split_exp _ _ _ _ _ _ _ _ hx hy]
  ring


theorem product_integrable (J L : Instance) (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (hh : 0 < h) :
    Integrable (separated J L ν u Q Z p h) := by
  rw [Measure.volume_eq_prod,funext (separated_eq J L hn hq hp hu h)]
  exact (scaled_int J hh.ne' (add_pos (ell_pos J) hh) 0 _).mul_prod
    (scaled_int L hh.ne' (add_pos (ell_pos L) hh) 0 _)

theorem separation (J L : Instance) (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (hh : 0 < h) (H : MellinBounds.Inputs) :
    weights J L ν u Q Z p = ∫ r, separated J L ν u Q Z p h r := by
  rw [Measure.volume_eq_prod,funext (separated_eq J L hn hq hp hu h),integral_prod_mul,
    weights,right_profile J H hh,right_profile L H hh,profile,profile,Complex.ofReal_mul,
    moment_real,moment_real]
  rfl

theorem baseFact (hn : 0 < ν) (hq : 0 < Q) : 0 < basePoint ν Q := by
  unfold basePoint; positivity

theorem scalar_form (J : Instance) (hn : 0 < ν) (hq : 0 < Q) (a t : ℝ) :
    let s := line a t
    scalar J ν Q a t =
      Functional.g s * power (2*J.D.q/(ν*Q)) s *
      Complex.Gamma ((ell J:ℂ)+s) / Complex.Gamma (ell J) := by
  have hb := base_pos J
  have hk := baseFact hn hq
  have e : 2*J.D.q/(ν*Q) = base J / basePoint ν Q := by
    unfold base basePoint
    field_simp
    ring
  dsimp only
  rw [e,power,Real.log_div hb.ne' hk.ne',Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,
      ← neg_mul,scalar,scaled,raw,factor_form,← power_eq hb,power]
  simp only [pow_zero,one_mul,Nat.cast_one,Complex.ofReal_one,Complex.one_cpow,div_one]
  ring

theorem gamma_ratio {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (ha' : a < 1) :
    Real.Gamma (x+a) / Real.Gamma x ≤ x^a := by
  have hg := Real.Gamma_pos_of_pos hx
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx
    (show 0 < x + 1 by positivity) (show 0 < 1-a by linarith) ha (by ring)
  rw [show (1-a)*x+a*(x+1) = x+a by ring,Real.Gamma_add_one hx.ne',
    Real.mul_rpow hx.le hg.le,mul_left_comm,← Real.rpow_add hg,sub_add_cancel,Real.rpow_one] at h
  exact (div_le_iff₀ hg).mpr h

theorem gamma_weight (J : Instance) (hn : ell J ≤ ν) (hq : J.D.q ≤ Q)
    (ha : 0 < h) (ha' : h < 1) (t : ℝ) :
    ‖scalar J ν Q h t‖ ≤ ‖Functional.g (line h t)‖ * 2 := by
  have hn' := (ell_pos J).trans_le hn
  have hq' := J.D.positive.trans_le hq
  have hq0 : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hq1 : (J.D.q:ℝ) ≤ Q := by exact_mod_cast hq
  have hg := Real.Gamma_pos_of_pos (ell_pos J)
  have hl := gamma_bound (z := (ell J:ℂ)+line h t)
    (by rw [Complex.add_re,Complex.ofReal_re,line_re]; exact add_pos (ell_pos J) ha)
  rw [Complex.add_re,Complex.ofReal_re,line_re] at hl
  rw [scalar_form J hn' hq' h t,norm_div,norm_mul,norm_mul,power_norm (by positivity),line_re,
    Complex.Gamma_ofReal,Complex.norm_of_nonneg hg.le,mul_assoc,mul_div_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he := (div_le_div_of_nonneg_right hl hg.le).trans (gamma_ratio (ell_pos J) ha ha')
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (2*J.D.q/(ν*Q))^h)).trans
  rw [← Real.mul_rpow (by positivity) (ell_pos J).le]
  have hb : 2*J.D.q/(ν*Q)*ell J ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul hq1 hn (ell_pos J).le (Nat.cast_nonneg _)]
  exact (Real.rpow_le_rpow (by have := ell_pos J; positivity) hb ha.le).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha'.le).trans_eq (Real.rpow_one _))


/-- A piecewise majorant resolving the integrable logarithm between h and 1. -/
def near (h : ℝ) := (Icc (0:ℝ) h).indicator (fun _ => 1/h)
def middle (h : ℝ) := (Ioc h 1).indicator (fun t => t⁻¹)
def side (h t : ℝ) := near h t + middle h t
def cover (h t : ℝ) := damping t + (side h t + side h (-t))

theorem near_int (h : ℝ) : Integrable (near h) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (continuousOn_const.integrableOn_Icc)

theorem middle_int (hh : 0 < h) : Integrable (middle h) := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc h 1) :=
    continuousOn_id.inv₀ (fun _ ht => (hh.trans_le ht.1).ne')
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc

theorem side_int (hh : 0 < h) : Integrable (side h) := (near_int h).add (middle_int hh)

theorem cover_int (hh : 0 < h) : Integrable (cover h) :=
  damping_integrable.add ((side_int hh).add (side_int hh).comp_neg)

theorem side_value (hh : 0 < h) (hs : h < 1) :
    (∫ t, side h t) = 1 + log (1/h) := by
  unfold side
  rw [integral_add (near_int h) (middle_int hh),near,middle,integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc,integral_Icc_eq_integral_Ioc,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left hh.le,smul_eq_mul,mul_one_div,div_self hh.ne',
    ← intervalIntegral.integral_of_le hs.le, integral_inv_of_pos hh zero_lt_one]

theorem cover_value (hh : 0 < h) (hs : h < 1) :
    (∫ t, cover h t) = (∫ t : ℝ, damping t) + 2*(1 + log (1/h)) := by
  unfold cover
  have hi : Integrable (fun t => side h t + side h (-t)) := (side_int hh).add (side_int hh).comp_neg
  rw [integral_add damping_integrable hi,
    integral_add (side_int hh) (side_int hh).comp_neg,integral_neg_eq_self,side_value hh hs]
  ring

theorem side_nonneg (hh : 0 < h) (t : ℝ) : 0 ≤ side h t :=
  add_nonneg (Set.indicator_nonneg (s := Icc (0:ℝ) h) (f := fun _ => 1/h)
    (fun _ _ => by positivity) t) (Set.indicator_nonneg (s := Ioc h 1)
    (f := fun x => x⁻¹) (fun _ hx => inv_nonneg.mpr (hh.trans hx.1).le) t)

theorem cover_nonneg (hh : 0 < h) (t : ℝ) : 0 ≤ cover h t :=
  add_nonneg (exp_pos _).le (add_nonneg (side_nonneg hh t) (side_nonneg hh (-t)))

theorem damping_cover (hh : 0 < h) (t : ℝ) :
    damping t / ‖line h t‖ ≤ cover h t := by
  have ha : h ≤ ‖line h t‖ := by
    simpa only [line_re,abs_of_pos hh] using Complex.abs_re_le_norm (line h t)
  have hb : |t| ≤ ‖line h t‖ := by
    simpa [line] using Complex.abs_im_le_norm (line h t)
  have hd : 0 < damping t := exp_pos _
  have he : damping t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  by_cases ht : |t| ≤ 1
  · have hg : damping t / ‖line h t‖ ≤ side h |t| := by
      by_cases hy : |t| ≤ h
      · have hx : |t| ∈ Icc (0:ℝ) h := ⟨abs_nonneg _,hy⟩
        rw [side,near,middle,indicator_of_mem hx,
          indicator_of_not_mem (show |t| ∉ Ioc h 1 from fun ht => not_lt_of_ge hy ht.1),add_zero]
        exact div_le_div₀ zero_le_one he hh ha
      · have hx : |t| ∈ Ioc h 1 := ⟨not_le.mp hy,ht⟩
        rw [side,near,middle,indicator_of_mem hx,
          indicator_of_not_mem (show |t| ∉ Icc (0:ℝ) h from fun ht => hy ht.2),zero_add,← one_div]
        exact div_le_div₀ zero_le_one he (hh.trans hx.1) hb
    unfold cover
    apply hg.trans
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
      linarith [side_nonneg hh (-t)]
    · rw [abs_of_nonpos h]
      linarith [side_nonneg hh t]
  · unfold cover
    exact (div_le_self hd.le ((not_le.mp ht).le.trans hb)).trans
      (le_add_of_nonneg_right (add_nonneg (side_nonneg hh t) (side_nonneg hh (-t))))

theorem gaussian (hh : 0 < h) (hs : h < 1) (t : ℝ) :
    ‖Functional.g (line h t)‖ ≤ exp 1/(2*π) * cover h t := by
  have hr : ((line h t)^2).re = h^2 - t^2 := by simp [pow_two,line,Complex.mul_re]
  rw [Functional.g,norm_div,Complex.norm_exp,hr,norm_mul,norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_ofNat,sub_eq_add_neg,Real.exp_add]
  have h₁ : exp (h^2) ≤ exp 1 := Real.exp_le_exp.mpr (by nlinarith)
  calc
    _ = exp (h^2)/(2*π) * (damping t / ‖line h t‖) := by rw [div_mul_div_comm];rfl
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right h₁ (by positivity)) (damping_cover hh t)
      (by unfold damping; positivity) (by positivity)


def loss (h : ℝ) := exp 1 / π * ((∫ t : ℝ, damping t) + 2*(1 + log (1/h)))

theorem scalar_int (J : Instance) (ν : ℝ) (Q : ℕ) (hh : 0 < h) :
    Integrable (scalar J ν Q h) :=
  scaled_int J hh.ne' (add_pos (ell_pos J) hh) 0 _

theorem scalar_mass (J : Instance) (hn : ell J ≤ ν) (hq : J.D.q ≤ Q)
    (hh : 0 < h) (hs : h < 1) :
    (∫ t, ‖scalar J ν Q h t‖) ≤ loss h := by
  have hi := (cover_int hh).const_mul (exp 1 / π)
  apply (integral_mono (scalar_int J ν Q hh).norm hi ?_).trans_eq
  · rw [integral_const_mul,cover_value hh hs,loss]
  intro t
  apply (gamma_weight J hn hq hh hs t).trans
  exact (mul_le_mul_of_nonneg_right (gaussian hh hs t) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by
    dsimp only
    field_simp
    ring)

theorem density_int (J L : Instance) (ν : ℝ) (Q : ℕ) (hh : 0 < h) :
    Integrable (density J L ν Q h) := by
  rw [Measure.volume_eq_prod]
  exact (scalar_int J ν Q hh).mul_prod (scalar_int L ν Q hh)

theorem density_mass (J L : Instance) (hn : ell J ≤ ν) (hn' : ell L ≤ ν)
    (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q) (hh : 0 < h) (hs : h < 1) :
    (∫ r, ‖density J L ν Q h r‖) ≤ (loss h)^2 := by
  rw [Measure.volume_eq_prod]
  simp only [density,norm_mul]
  rw [integral_prod_mul (fun t => ‖scalar J ν Q h t‖) (fun t => ‖scalar L ν Q h t‖),sq]
  have hi := scalar_mass J hn hq hh hs
  exact mul_le_mul hi (scalar_mass L hn' hq' hh hs) (integral_nonneg fun _ => norm_nonneg _)
    ((integral_nonneg fun _ => norm_nonneg _).trans hi)

theorem log_loss (K : ℝ) (hk : 1 < log K) :
    loss (1/log K) ≤ (exp 1/π*((∫ t : ℝ, damping t)+2)) * (1+log (log K)) := by
  have hn : 0 ≤ ∫ t : ℝ, damping t := integral_nonneg fun _ => (exp_pos _).le
  have h₀ := Real.log_nonneg hk.le
  rw [loss,one_div_one_div,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)


/-- Both vertical lines have the same real part, so the first ratio is
unitary. The second ratio requires only the upper bound d/c ≤ K. -/
theorem left_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h t t' : ℝ) :
    ‖left a b (line h t) (line h t')‖ = 1 := by
  rw [left,power_norm (div_pos ha hb)]
  simp [Complex.div_ofNat_re,line_re]

theorem inserted_bound (hu : 0 < u) (hh : 0 < h) (t : ℝ) :
    ‖insertion u (line h t)‖ ≤ 1 := by
  rw [insertion,power_norm (Nat.cast_pos.mpr hu),Complex.neg_re,line_re,Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hu) hh.le)

theorem right_bound {c d K : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hk : 1 < log K) (hle : d/c ≤ K) (t t' : ℝ) :
    ‖right c d (line (1/log K) t) (line (1/log K) t')‖ ≤ exp 1 := by
  have hk' : 0 < log K := zero_lt_one.trans hk
  rw [right,power_norm (div_pos hd hc),Complex.div_ofNat_re,Complex.add_re,line_re,line_re,
    add_self_div_two,Real.rpow_def_of_pos (div_pos hd hc)]
  apply Real.exp_le_exp.mpr
  simpa [hk'.ne'] using mul_le_mul_of_nonneg_right (Real.log_le_log (div_pos hd hc) hle)
    (one_div_pos.mpr hk').le

theorem candidate_right {K : ℝ} (hp : Candidate Z p) (hk : 1 < log K) (hZ : (Z:ℝ) ≤ K)
    (t t' : ℝ) :
    ‖right p.1 (D Z p) (line (1/log K) t) (line (1/log K) t')‖ ≤ exp 1 := by
  have hc : (1:ℝ) ≤ p.1 := by exact_mod_cast hp.1
  apply right_bound (zero_lt_one.trans_le hc) (D_pos hp) hk _ t t'
  apply (div_le_self (D_pos hp).le hc).trans
  exact (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).trans hZ


/-- The common scalar occurs outside all sums in u,v and the
factorizations. The factor exp(1) makes the remaining functions
bounded by one on the candidate support. -/
def scalarDensity (J L : Instance) (K : ℝ) (Q : ℕ) (r : ℝ × ℝ) :=
  (exp 1:ℂ) * density J L (K-1) Q (1/log K) r

def leftFactor (K : ℝ) (r : ℝ × ℝ) (a b : ℝ) :=
  left a b (line (1/log K) r.1) (line (1/log K) r.2)

def rightFactor (K : ℝ) (r : ℝ × ℝ) (c d : ℝ) :=
  right c d (line (1/log K) r.1) (line (1/log K) r.2) / (exp 1:ℂ)

def insertFactor (K : ℝ) (r : ℝ × ℝ) (u : ℕ) := insertion u (line (1/log K) r.1)

def weightFactor (K : ℝ) (r : ℝ × ℝ) (u Z : ℕ) (p : Triple) :=
  insertFactor K r u * leftFactor K r (A p) (B p) * rightFactor K r p.1 (D Z p)

variable {K : ℝ}

theorem factors_bounded (hp : Candidate Z p) (hu : 0 < u) (hk : 1 < log K)
    (hZ : (Z:ℝ) ≤ K) (r : ℝ × ℝ) :
    ‖insertFactor K r u‖ ≤ 1 ∧ ‖leftFactor K r (A p) (B p)‖ = 1 ∧
      ‖rightFactor K r p.1 (D Z p)‖ ≤ 1 := by
  refine ⟨inserted_bound hu (one_div_pos.mpr (zero_lt_one.trans hk)) _,
    left_bound (A_pos hp) (B_pos hp) _ _ _,?_⟩
  rw [rightFactor,norm_div,Complex.norm_of_nonneg (exp_pos _).le,div_le_one (exp_pos _)]
  exact candidate_right hp hk hZ _ _

theorem unity_bound (hp : Candidate Z p) (hu : 0 < u) (hk : 1 < log K) (hZ : (Z:ℝ) ≤ K)
    (r : ℝ × ℝ) : ‖weightFactor K r u Z p‖ ≤ 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := factors_bounded hp hu hk hZ r
  rw [weightFactor,norm_mul,norm_mul,h₂,mul_one]
  exact mul_le_one₀ h₁ (norm_nonneg _) h₃

theorem exact_factorization (J L : Instance) (K : ℝ) (u Q Z : ℕ) (p : Triple) (r : ℝ × ℝ) :
    scalarDensity J L K Q r * weightFactor K r u Z p =
      separated J L (K-1) u Q Z p (1/log K) r := by
  have he : (exp 1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  unfold scalarDensity weightFactor separated insertFactor leftFactor rightFactor
  dsimp only
  field_simp
  ring

def constant := exp 1 * (exp 1/π*((∫ t : ℝ, damping t)+2))^2

theorem constant_pos : 0 < constant := by
  have h : 0 ≤ ∫ t : ℝ, damping t := integral_nonneg fun _ => (exp_pos _).le
  unfold constant
  positivity

theorem common_integrable (J L : Instance) (Q : ℕ) (hk : 1 < log K) :
    Integrable (scalarDensity J L K Q) :=
  (density_int J L _ _ (one_div_pos.mpr (zero_lt_one.trans hk))).const_mul _

theorem common_mass (J L : Instance) (hk : 1 < log K) (h₁ : ell J ≤ K-1) (h₂ : ell L ≤ K-1)
    (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q) :
    (∫ r, ‖scalarDensity J L K Q r‖) ≤ constant * (1+log (log K))^2 := by
  have ht := zero_lt_one.trans hk
  have hh := one_div_pos.mpr ht
  have hs : 1 / log K < 1 := (div_lt_one ht).mpr hk
  simp_rw [scalarDensity,norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
  rw [integral_const_mul,constant,mul_assoc (exp 1),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (exp_pos 1).le
  apply (density_mass J L h₁ h₂ hq hq' hh hs).trans
  apply pow_le_pow_left₀ _ (log_loss K hk)
  exact (integral_nonneg fun _ => norm_nonneg _).trans (scalar_mass J h₁ hq hh hs)


open Poisson
variable {χ ψ : Primitive}

def bare (K : ℝ) (i : Period Q χ) (j : Period Q ψ) (v : ℕ) (p : Triple) :=
  coefficient i j v p * principalTerm (K-1) Q (Q^2*v) p 1

def freeSum (K : ℝ) (i : Period Q χ) (j : Period Q ψ) (u v : ℕ) (r : ℝ × ℝ) :=
  ∑ p ∈ candidates (Q^2*v), bare K i j v p * weightFactor K r u (Q^2*v) p

/-- The same density is valid for every u,v. Hence the interchange
with a dual sum of test coefficients costs just one Mellin norm. -/
theorem main_split (J L : Instance) (hk : 1 < log K) (hn : 0 < K-1)
    (i : Period Q χ) (j : Period Q ψ) (hu : 0 < u) (v : ℕ) (H : MellinBounds.Inputs) :
    Integrable (fun r => scalarDensity J L K Q r * freeSum K i j u v r) ∧
    main J L K i j u v =
      ∫ r, scalarDensity J L K Q r * freeSum K i j u v r := by
  have hh := one_div_pos.mpr (zero_lt_one.trans hk)
  let Z := Q^2*v
  let f := fun p r => bare K i j v p * separated J L (K-1) u Q Z p (1/log K) r
  have hi (p) (hp : p ∈ candidates Z) : Integrable (f p) :=
    (product_integrable J L hn (period_pos i) (mem_candidates.mp hp) hu hh).const_mul _
  have he (r : ℝ × ℝ) : scalarDensity J L K Q r * freeSum K i j u v r =
      ∑ p ∈ candidates Z, f p r := by
    rw [freeSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      dsimp only [f,Z]
      rw [mul_left_comm,exact_factorization]
  simp_rw [he]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  unfold main sum
  apply Finset.sum_congr rfl
  intro p hp
  have hw := separation J L hn (period_pos i) (mem_candidates.mp hp) hu hh H
  dsimp only [f,bare,Z]
  rw [integral_const_mul,hw]
  unfold principalTerm leading
  ring

theorem cost_transfer (J L : Instance) (hk : 1 < log K) (h₁ : ell J ≤ K-1)
    (h₂ : ell L ≤ K-1) (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q)
    (f : ℝ × ℝ → ℂ) {X : ℝ} (hX : 0 ≤ X) (hf : ∀ r, ‖f r‖ ≤ X) :
    ‖∫ r, scalarDensity J L K Q r * f r‖ ≤
      constant * (1+log (log K))^2 * X := by
  apply (norm_integral_le_of_norm_le ((common_integrable J L Q hk).norm.mul_const X)
    (Filter.Eventually.of_forall fun r => ?_)).trans
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (common_mass J L hk h₁ h₂ hq hq') hX
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf r) (norm_nonneg _)


/-- Arbitrary finite dual sums. The coefficient β may include the
weights 1/(u√v), the signs and the Petersson constants. -/
theorem weighted_transfer (J L : Instance) (hk : 1 < log K) (h₁ : ell J ≤ K-1)
    (h₂ : ell L ≤ K-1) (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q)
    (i : Period Q χ) (j : Period Q ψ) (H : MellinBounds.Inputs)
    {ι : Type*} (S : Finset ι) (U V : ι → ℕ) (β : ι → ℂ)
    (hu : ∀ m ∈ S, 0 < U m) {X : ℝ} (hX : 0 ≤ X)
    (hb : ∀ r : ℝ × ℝ, ‖∑ m ∈ S, β m * freeSum K i j (U m) (V m) r‖ ≤ X) :
    ‖∑ m ∈ S, β m * main J L K i j (U m) (V m)‖ ≤
      constant * (1+log (log K))^2 * X := by
  have hn := (ell_pos J).trans_le h₁
  have hm (m : ι) (h : m ∈ S) := main_split J L hk hn i j (hu m h) (V m) H
  refine le_trans (le_of_eq (congrArg norm ?_)) (cost_transfer J L hk h₁ h₂ hq hq' _ hX hb)
  simp only [Finset.mul_sum]
  have hi (m : ι) (h : m ∈ S) : Integrable (fun r =>
      scalarDensity J L K Q r * (β m * freeSum K i j (U m) (V m) r)) := by
    simp_rw [mul_left_comm _ (β m)]
    exact (hm m h).1.const_mul (β m)
  rw [integral_finset_sum S hi]
  refine Finset.sum_congr rfl fun m h => ?_
  simp_rw [mul_left_comm _ (β m),integral_const_mul,(hm m h).2]

/-- If positive Mellin scales are fixed, the logarithmic cost can be
absorbed into an arbitrary power of the weight before choosing the data. -/
theorem absorb {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℝ in Filter.atTop, 1 < log k ∧ constant * (1+log (log k))^2 ≤ k^ε := by
  have hp := constant_pos
  have hg := (isLittleO_log_rpow_rpow_atTop 2 he).bound
    (show 0 < (4*constant)⁻¹ by positivity)
  filter_upwards [hg,Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 1),
    Filter.eventually_gt_atTop 0] with k ht hk hk'
  refine ⟨hk,?_⟩
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg
    (Real.rpow_pos_of_pos hk' ε).le] at ht
  have hc : 1+log (log k) ≤ 2*log k := by linarith [Real.log_le_self (zero_le_one.trans hk.le)]
  have hs := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hk.le)) hc 2
  apply (mul_le_mul_of_nonneg_left hs hp.le).trans
  rw [mul_pow]
  apply le_trans _ (show 4*constant*(log k)^2 ≤ k^ε from (le_inv_mul_iff₀ (by positivity)).mp ht)
  exact le_of_eq (by ring)


/-- The contracted sum has no Mellin weights left. All dependence on
the two factorizations occurs through independently bounded functions.
Using total functions also fixes the domain off the coprime locus. -/
def contract (K : ℝ) (i : Period Q χ) (j : Period Q ψ) (v : ℕ)
    (f g : ℕ → ℕ → ℂ) :=
  ∑ p ∈ candidates (Q^2*v), bare K i j v p *
    (f p.2.1.natAbs p.2.2.natAbs * g p.1 (y (Q^2*v) p / p.1))

def clip (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else 0

theorem clip_bound (z : ℂ) : ‖clip z‖ ≤ 1 := by
  unfold clip
  split
  · assumption
  · simp

def Xfamily (K : ℝ) (r : ℝ × ℝ) (a b : ℕ) := clip (leftFactor K r a b)
def Yfamily (K : ℝ) (r : ℝ × ℝ) (c d : ℕ) := clip (rightFactor K r c d)

theorem contract_eq (hk : 1 < log K) (i : Period Q χ) (j : Period Q ψ)
    (hu : 0 < u) {v : ℕ} (hz : ((Q^2*v:ℕ):ℝ) ≤ K) (r : ℝ × ℝ) :
    freeSum K i j u v r =
      insertFactor K r u * contract K i j v (Xfamily K r) (Yfamily K r) := by
  rw [freeSum,contract,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨_,hl,hr⟩ := factors_bounded (mem_candidates.mp hp) hu hk hz r
  change _ = insertFactor K r u * (bare K i j v p *
    (clip (leftFactor K r (A p) (B p)) * clip (rightFactor K r p.1 (D (Q^2*v) p))))
  rw [clip,if_pos hl.le,clip,if_pos hr,weightFactor]
  ring

/-- An estimate for arbitrary bounded coefficients in the separated
finite sum implies the same estimate up to one logarithmic factor
for the actual weighted sum, without a termwise triangle inequality. -/
theorem uniform_bound (J L : Instance) (hk : 1 < log K) (h₁ : ell J ≤ K-1)
    (h₂ : ell L ≤ K-1) (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q)
    (i : Period Q χ) (j : Period Q ψ) (H : MellinBounds.Inputs)
    {ι : Type*} (S : Finset ι) (U V : ι → ℕ) (β : ι → ℂ)
    (hu : ∀ m ∈ S, 0 < U m) (hz : ∀ m ∈ S, ((Q^2*V m:ℕ):ℝ) ≤ K)
    {X : ℝ} (hX : 0 ≤ X)
    (hb : ∀ (f g : ℕ → ℕ → ℂ) (γ : ι → ℂ),
      (∀ a b, ‖f a b‖ ≤ 1) → (∀ c d, ‖g c d‖ ≤ 1) → (∀ m ∈ S, ‖γ m‖ ≤ ‖β m‖) →
      ‖∑ m ∈ S, γ m * contract K i j (V m) f g‖ ≤ X) :
    ‖∑ m ∈ S, β m * main J L K i j (U m) (V m)‖ ≤
      constant * (1+log (log K))^2 * X := by
  apply weighted_transfer J L hk h₁ h₂ hq hq' i j H S U V β hu hX
  intro r
  let γ := fun m => β m * insertFactor K r (U m)
  have hg (m : ι) (h : m ∈ S) : ‖γ m‖ ≤ ‖β m‖ := by
    dsimp only [γ]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (inserted_bound (hu m h) (one_div_pos.mpr (zero_lt_one.trans hk)) _)
  refine le_trans (le_of_eq (congrArg norm ?_))
    (hb (Xfamily K r) (Yfamily K r) γ (fun _ _ => clip_bound _) (fun _ _ => clip_bound _) hg)
  refine Finset.sum_congr rfl fun m h => ?_
  rw [contract_eq hk i j (hu m h) (hz m h) r,← mul_assoc]



open Aggregate Arithmetic.Sieve

/-- The complex coefficient whose real part occurs in the dual square
sum over uv ≤ R in §8. -/
def dualCoeff (β : ℕ → ℝ) (κ : ℕ → ℂ) (ω : ℂ) (u v : ℕ) :=
  (β (u*v):ℂ) * (4 * κ u / (√(u:ℝ):ℂ) * (2*π*ω)) / (√((u*v:ℕ):ℝ):ℂ)

theorem dual_eq (β : ℕ → ℝ) (κ : ℕ → ℂ) (ω z : ℂ) (u v : ℕ) :
    (dualCoeff β κ ω u v * z).re = β (u*v) * entry u v (κ u) ω z := by
  rw [dualCoeff,div_mul_eq_mul_div,mul_assoc,Complex.div_ofReal_re,Complex.re_ofReal_mul,
    entry,mul_div_assoc]

theorem dual_norm {β : ℕ → ℝ} {κ : ℕ → ℂ} {ω : ℂ}
    (hb : ∀ n, |β n| ≤ 1) (hc : ∀ n, ‖κ n‖ ≤ 1) (hw : ‖ω‖ = 1) (u v : ℕ) :
    ‖dualCoeff β κ ω u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ)) := by
  rw [dualCoeff,norm_div,norm_mul,norm_mul,norm_div,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,Complex.norm_ofNat,
    Complex.norm_of_nonneg pi_pos.le,hw,Complex.norm_of_nonneg (sqrt_nonneg _),
    Complex.norm_of_nonneg (sqrt_nonneg _),Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ ≤ (1 * ((4 * 1 / √(u:ℝ)) * (2*π*1))) / (√(u:ℝ)*√(v:ℝ)) := by
      gcongr
      · exact hb _
      · exact hc _
    _ = _ := by
      rw [one_mul,mul_one,mul_one,div_mul_eq_mul_div,div_div]
      rw [← mul_assoc (√(u:ℝ)) (√(u:ℝ)),← sq,sq_sqrt (Nat.cast_nonneg _)]
      ring

/-- Dual norm estimate in exactly the index range of the square
moment. Only the contracted finite sum still needs to be bounded. -/
theorem square_transfer (J : Instance) {η R : ℝ} (hη : 0 < η)
    (hR : TraceError.InRange J η R) (hk : 1 < log (Sieve.K J))
    (H : MellinBounds.Inputs) (i : Period J.D.q χ) (j : Period J.D.q ψ)
    {β : ℕ → ℝ} {κ : ℕ → ℂ} {ω : ℂ}
    (hb : ∀ n, |β n| ≤ 1) (hc : ∀ n, ‖κ n‖ ≤ 1) (hw : ‖ω‖ = 1)
    {X : ℝ} (hX : 0 ≤ X)
    (ht : ∀ (f g : ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℂ),
      (∀ a b, ‖f a b‖ ≤ 1) → (∀ c d, ‖g c d‖ ≤ 1) →
      (∀ u ∈ indices R, ∀ v ∈ indices (R/u), ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ))) →
      ‖∑ u ∈ indices R, ∑ v ∈ indices (R/u), γ u v * contract (Sieve.K J) i j v f g‖ ≤ X) :
    |∑ u ∈ indices R, ∑ v ∈ indices (R/u),
      β (u*v) * entry u v (κ u) ω (main J J (Sieve.K J) i j u v)| ≤
      constant * (1+log (log (Sieve.K J)))^2 * X := by
  let S := (indices R).sigma (fun u => indices (R/u))
  have h₁ : ell J ≤ Sieve.K J - 1 := by
    have he : 1 ≤ ell J := by unfold ell; exact_mod_cast J.F.weight_pos
    linarith [twice_ell J]
  have hu (m : Σ _ : ℕ, ℕ) (h : m ∈ S) : 0 < m.1 :=
    (Finset.mem_Icc.mp (Finset.mem_sigma.mp h).1).1
  have hz (m : Σ _ : ℕ, ℕ) (h : m ∈ S) : ((J.D.q^2*m.2:ℕ):ℝ) ≤ Sieve.K J := by
    have hh : (1:ℝ) ≤ m.1 := by exact_mod_cast hu m h
    have hm := Finset.mem_sigma.mp h
    rw [Nat.cast_mul,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (Nat.cast_nonneg m.2) hh) (sq_nonneg _)).trans ?_
    exact (TraceError.saddle_range hR hm.1 hm.2).trans
      ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
        (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  simp_rw [← dual_eq,← Complex.re_sum]
  rw [Finset.sum_sigma']
  refine (Complex.abs_re_le_norm _).trans (uniform_bound J J hk h₁ h₁ le_rfl le_rfl i j H S
    Sigma.fst Sigma.snd (fun m => dualCoeff β κ ω m.1 m.2) hu hz hX ?_)
  intro f g γ hf hg hγ
  have hf' := ht f g (fun u v => γ ⟨u,v⟩) hf hg (fun u hu v hv =>
    (hγ ⟨u,v⟩ (Finset.mem_sigma.mpr ⟨hu,hv⟩)).trans (dual_norm hb hc hw u v))
  rw [Finset.sum_sigma'] at hf'
  exact hf'

end QuadraticTwists.SaddleMellin
