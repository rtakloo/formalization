import QuadraticTwists.DiffTraceReality
import QuadraticTwists.DiffTraceShift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Taylor algebra for the passage to z=Ts in §21.1. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Finset Topology Filter
open scoped ContDiff

def coeff (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial:ℂ)

theorem shift_coeff (f : ℂ → ℂ) (n : ℕ) :
    coeff (deriv f) n = ((n+1:ℕ):ℂ) * coeff f (n+1) := by
  rw [coeff,coeff,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
  have h : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [← mul_div_assoc,mul_div_mul_left _ _ h]

theorem sum_shift (a b : ℕ → ℂ) (n : ℕ) :
    ((n+1:ℕ):ℂ) * (∑ k ∈ range (n+2), a k*b (n+1-k)) =
    (∑ k ∈ range (n+1), ((k+1:ℕ):ℂ)*a (k+1)*b (n-k)) +
    (∑ k ∈ range (n+1), a k*(((n-k+1:ℕ):ℂ)*b (n-k+1))) := by
  have he : ((n+1:ℕ):ℂ) * (∑ k ∈ range (n+2), a k*b (n+1-k)) =
      (∑ k ∈ range (n+2), (k:ℂ)*a k*b (n+1-k)) +
      (∑ k ∈ range (n+2), a k*(((n+1-k:ℕ):ℂ)*b (n+1-k))) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [Nat.cast_sub (by omega)]
    ring
  rw [he,sum_range_succ' _ (n+1),sum_range_succ _ (n+1)]
  simp only [Nat.cast_zero,zero_mul,mul_zero,Nat.sub_self,add_zero,Nat.add_sub_add_right]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  rw [show n+1-k = n-k+1 by omega]

theorem coeff_mul (n : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeff (f*g) n = ∑ k ∈ range (n+1), coeff f k * coeff g (n-k) := by
  induction n generalizing f g with
  | zero => simp [coeff]
  | succ n ih =>
    have he : deriv (f*g) =ᶠ[𝓝 0] deriv f*g + f*deriv g := by
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z hz hw
      exact deriv_mul hz.differentiableAt hw.differentiableAt
    apply mul_left_cancel₀ (show ((n+1:ℕ):ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [← shift_coeff,sum_shift]
    have hd : coeff (deriv (f*g)) n = coeff (deriv f*g) n + coeff (f*deriv g) n := by
      rw [coeff,he.iteratedDeriv_eq n,
        iteratedDeriv_add (hf.deriv.mul hg).contDiffAt (hf.mul hg.deriv).contDiffAt,
        add_div]
      rfl
    rw [hd,ih hf.deriv hg,ih hf hg.deriv]
    simp only [shift_coeff]

theorem rescale (n : ℕ) (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun z => f (c*z)) 0 = c^n * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hc : ContinuousAt (fun z : ℂ => c*z) 0 := by fun_prop
    have he : deriv (fun z => f (c*z)) =ᶠ[𝓝 0] fun z => c * deriv f (c*z) := by
      have hb : Tendsto (fun z : ℂ => c*z) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
      filter_upwards [hb.eventually hf.eventually_analyticAt] with z hz
      exact ((hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul c)).deriv).trans (by ring)
    have hd : AnalyticAt ℂ (fun z => deriv f (c*z)) 0 :=
      (show AnalyticAt ℂ (deriv f) (c*0) by simpa using hf.deriv).comp (by fun_prop : AnalyticAt ℂ (fun z => c*z) 0)
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,
      iteratedDeriv_const_mul hd.contDiffAt,ih hf.deriv,iteratedDeriv_succ',pow_succ]
    ring

open Arithmetic Arithmetic.MellinBounds Arithmetic.SmoothMellin Sieve

theorem aux_analytic (I : Instance) (x : ℝ) : AnalyticAt ℂ (aux I x) 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have h : ContinuousAt (fun z : ℂ => ell I + z.re) 0 := by fun_prop
  filter_upwards [h.eventually (lt_mem_nhds (show 0 < ell I + (0:ℂ).re by simpa using ell_pos I))]
    with z hz using aux_diff I x z hz

theorem aux_scaled (I : Instance) {T : ℝ} (ht : T ≠ 0) (u : ℝ) :
    (fun z : ℂ => aux I (Real.exp (T*u)) ((T:ℂ)⁻¹*z)) =
      arch (K I) I.D.q T * (fun z => Complex.exp ((-u:ℝ)*z)) := by
  funext z
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast ht
  have hK : K I/2 = (I.F.halfWeight:ℝ) := by rw [twice_ell]; unfold ell; ring
  have hq := base_pos I
  have he : (I.D.q:ℂ) / (2*Real.pi) = ((base I:ℝ):ℂ) := by unfold base; push_cast; rfl
  rw [Pi.mul_apply,aux,Real.log_exp,MellinBounds.factor,Nat.cast_one,Complex.one_cpow,div_one,
    Functional.factorAt,he,Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'),
    ← Complex.ofReal_log hq.le,arch,hK]
  unfold base
  push_cast
  rw [show -((T:ℂ)⁻¹*z)*(T*u) = -(u:ℂ)*z by field_simp;ring,show (T:ℂ)⁻¹*z = z/T by ring]
  ring

theorem exp_coeff (u : ℝ) (n : ℕ) :
    coeff (fun z => Complex.exp ((-u:ℝ)*z)) n = (ec (-u) n:ℂ) := by
  rw [coeff,iteratedDeriv_cexp_const_mul]
  simp [ec]

theorem B_eq (I : Instance) {T : ℝ} (ht : 1 ≤ T) (hK : 2 < K I) (j : ℕ) (u : ℝ) :
    B I T j (Real.exp (T*u)) = residue j (jet (arch (K I) I.D.q T)) u := by
  have ht' : T ≠ 0 := by linarith
  have hd : AnalyticAt ℂ (arch (K I) I.D.q T) 0 :=
    (arch_diff hK ht).analyticAt (Metric.ball_mem_nhds _ (by norm_num))
  have hg : AnalyticAt ℂ (fun z => Complex.exp ((-u:ℝ)*z)) 0 := by fun_prop
  have h := coeff_mul j hd hg
  rw [← aux_scaled I ht' u, coeff,rescale j _ (aux_analytic I _)] at h
  have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hr : iteratedDeriv j (aux I (Real.exp (T*u))) 0 / (T:ℂ)^j =
      (residue j (jet (arch (K I) I.D.q T)) u : ℂ) := by
    rw [residue,convolution,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul,arch_real hK ht,← exp_coeff]
    rw [inv_pow,mul_comm _ (iteratedDeriv j _ _),← div_eq_mul_inv,div_eq_iff hf] at h
    exact h.trans (mul_comm _ _)
  rw [B,hr,Complex.ofReal_re]

end QuadraticTwists.DiffTrace
