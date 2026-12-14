import QuadraticTwists.Amplitude
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Integration by parts through the angular transition in §6 -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Filter Topology MeasureTheory
open scoped ContDiff

def angleCut (x : ℝ) := smoothTransition ((256*x^2-1)/3)

theorem angleCut_zero {x : ℝ} (h : |x| ≤ 1/16) : angleCut x = 0 := by
  apply smoothTransition.zero_of_nonpos
  nlinarith [sq_abs x, abs_nonneg x]

theorem angleCut_one {x : ℝ} (h : 1/8 ≤ |x|) : angleCut x = 1 := by
  apply smoothTransition.one_of_one_le
  nlinarith [sq_abs x]

theorem angleCut_bounds (x : ℝ) : 0 ≤ angleCut x ∧ angleCut x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem angleCut_smooth : ContDiff ℝ ∞ angleCut :=
  smoothTransition.contDiff.comp (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _)

theorem angleCut_continuous : Continuous angleCut := angleCut_smooth.continuous

namespace Periodic

def Norms (a : ℝ → ℝ) (D : ℕ → ℝ) (X : ℝ) := ∀ n x, |iteratedDeriv n a x| ≤ D n * X^n

theorem product {a b : ℝ → ℝ} {D E : ℕ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {X : ℝ}
    (h : Norms a D X) (g : Norms b E X) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (a*b) x| ≤
      (∑ i ∈ Finset.range (n+1), n.choose i * D i * E (n-i)) * X^n := by
  have hu := norm_iteratedFDeriv_mul_le (contDiff_infty.mp ha n) (contDiff_infty.mp hb n) x (n:=n) le_rfl
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hu
  refine le_trans hu ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have he : i+(n-i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (h i x) (by positivity)) (g (n-i) x)
    (abs_nonneg _) (by have := (abs_nonneg _).trans (h i x); positivity)).trans_eq
  conv_rhs => arg 2; rw [← he,pow_add]
  ring

theorem next {a b : ℝ → ℝ} {D E : ℕ → ℝ} {X : ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : Norms a D X) (g : Norms b E X) (hx : 0 < X) :
    Norms (fun x => (1/X)*deriv (a*b) x)
      (fun n => ∑ i ∈ Finset.range (n+2), (n+1).choose i * D i * E (n+1-i)) X := by
  intro n x
  have hd : ContDiff ℝ ∞ (deriv (a*b)) := (contDiff_infty_iff_deriv.mp (ha.mul hb)).2
  rw [iteratedDeriv_const_mul ((contDiff_infty.mp hd n).contDiffAt (x:=x)),abs_mul,
    abs_of_pos (by positivity : 0 < 1/X),← iteratedDeriv_succ']
  apply (mul_le_mul_of_nonneg_left (product ha hb h g (n+1) x) (by positivity : 0 ≤ 1/X)).trans_eq
  rw [pow_succ]
  field_simp
  rw [mul_assoc]

def osc (a : ℝ → ℝ) (F : ℝ → ℂ) := ∫ x in -π..π, (a x : ℂ) * F x

set_option maxHeartbeats 900000 in
theorem once {a b g : ℝ → ℝ} {F : ℝ → ℂ} {K X : ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hp : Function.Periodic a (2*π)) (hq : Function.Periodic b (2*π))
    (hf : Function.Periodic F (2*π)) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt F (((K:ℂ)*Complex.I) * (g x : ℂ) * F x) x)
    (hi : ∀ x ∈ tsupport a, b x * g x = 1)
    (hk : 0 < K) (hx : 0 < X) :
    ‖osc a F‖ = X/K * ‖osc (fun x => (1/X)*deriv (a*b) x) F‖ := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hs : ContDiff ℝ ∞ (a*b) := ha.mul hb
  have ht := (contDiff_infty_iff_deriv.mp hs).2.continuous
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -π) (b := π) (u := fun x => ((a*b) x : ℂ)) (v := F)
    (u' := fun x => ((deriv (a*b) x:ℝ) : ℂ)) (v' := fun x => (K:ℂ)*Complex.I*(g x : ℂ)*F x)
    (Complex.continuous_ofReal.comp hs.continuous).continuousOn hc.continuousOn
    (fun x _ => ((contDiff_infty_iff_deriv.mp hs).1 x).hasDerivAt.ofReal_comp)
    (fun x _ => hd x)
    ((Complex.continuous_ofReal.comp ht).intervalIntegrable _ _) (by
      apply Continuous.intervalIntegrable; fun_prop)
  have hpi : -π + 2*π = π := by ring
  have h1 := hp (-π)
  have h2 := hq (-π)
  have h3 := hf (-π)
  rw [hpi] at h1 h2 h3
  have eq (x : ℝ) : ((a*b) x : ℂ) * (K * Complex.I * (g x : ℂ) * F x) =
      (K:ℂ) * Complex.I * ((a x : ℂ)*F x) := by
    by_cases hz : a x = 0
    · simp [hz]
    have hbg : (b x : ℂ) * g x = 1 := by exact_mod_cast hi x (subset_tsupport _ hz)
    rw [Pi.mul_apply,Complex.ofReal_mul]
    linear_combination (K:ℂ)*Complex.I*a x*F x * hbg
  simp_rw [eq] at he
  rw [intervalIntegral.integral_const_mul,Pi.mul_apply,Pi.mul_apply,h1,h2,h3,sub_self,zero_sub] at he
  have hl := congrArg norm he
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
    Complex.norm_I,mul_one,norm_neg] at hl
  unfold osc
  simp_rw [Complex.ofReal_mul (1/X),mul_assoc]
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < 1/X by positivity),← hl]
  field_simp
  ring


theorem repeated (m : ℕ) (D E : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (K X : ℝ) (a b g : ℝ → ℝ) (F : ℝ → ℂ),
    0 < K → 0 < X → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    Function.Periodic a (2*π) → Function.Periodic b (2*π) →
    Function.Periodic F (2*π) → Continuous g →
    (∀ x, HasDerivAt F (((K:ℂ)*Complex.I) * (g x : ℂ) * F x) x) →
    (∀ x, ‖F x‖ = 1) → (∀ x ∈ tsupport a, b x * g x = 1) →
    Norms a D X → Norms b E X →
    ‖osc a F‖ ≤ L*(X/K)^m := by
  induction m generalizing D with
  | zero =>
    refine ⟨2*π*(1+|D 0|), by positivity,?_⟩
    intro K X a b g F hk hx ha hb hp hq hf hg hd hu hi he he'
    have h0 (x : ℝ) (_ : x ∈ Set.uIoc (-π) π) : ‖(a x:ℂ) * F x‖ ≤ 1+|D 0| := by
      rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs]
      have hot := he 0 x
      rw [iteratedDeriv_zero,pow_zero,mul_one] at hot
      linarith [le_abs_self (D 0)]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const h0).trans_eq
    rw [abs_of_nonneg (by linarith [pi_pos] : 0 ≤ π - -π)]
    ring
  | succ m ih =>
    obtain ⟨L,hL,h⟩ := ih
      (fun n => ∑ i ∈ Finset.range (n+2), (n+1).choose i * D i * E (n+1-i))
    refine ⟨L,hL,?_⟩
    intro K X a b g F hk hx ha hb hp hq hf hg hd hu hi he he'
    let c := fun x => 1/X * deriv (a*b) x
    have hs : ContDiff ℝ ∞ c :=
      contDiff_const.mul (contDiff_infty_iff_deriv.mp (ha.mul hb)).2
    have hc : Function.Periodic c (2*π) := by
      intro x
      have e : (fun t => (a*b) (t+2*π)) = a*b := by
        funext t
        simp only [Pi.mul_apply,hp t,hq t]
      unfold c
      rw [← deriv_comp_add_const,e]
    have ht : tsupport c ⊆ tsupport a := by
      refine closure_minimal ?_ (isClosed_tsupport a)
      intro x hx'
      have hx'' : x ∈ Function.support (deriv (a*b)) := right_ne_zero_of_mul (show c x ≠ 0 from hx')
      exact tsupport_mul_subset_left (f:=a) (g:=b) (support_deriv_subset hx'')
    rw [once ha hb hp hq hf hg hd hi hk hx]
    apply (mul_le_mul_of_nonneg_left
      (h K X c b g F hk hx hs hb hc hq hf hg hd hu (fun x hh => hi x (ht hh))
        (next ha hb he he' hx) he') (by positivity : 0 ≤ X/K)).trans_eq
    ring

theorem profile (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ D : ℕ → ℝ, ∀ (g : ℝ → ℝ) (X : ℝ), ContDiff ℝ ∞ g →
    (∀ i : ℕ, 1 ≤ i → ∀ x, |iteratedDeriv i g x| ≤ X^i) → Norms (f ∘ g) D X := by
  have he (i : ℕ) : HasCompactSupport (iteratedDeriv i f) := by
    induction i with
    | zero => simpa using hc
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have ht (i : ℕ) : ∃ L : ℝ, ∀ x, ‖iteratedDeriv i f x‖ ≤ L :=
    (he i).exists_bound_of_continuous ((contDiff_infty.mp hf i).continuous_iteratedDeriv i le_rfl)
  choose L hL using ht
  refine ⟨fun n => n.factorial * ∑ i ∈ Finset.range (n+1), L i,?_⟩
  intro g X hg hn n x
  have hv : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ ∑ j ∈ Finset.range (n+1), L j := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hL i _).trans (Finset.single_le_sum (f:=L)
      (fun j _ => (norm_nonneg _).trans (hL j 0)) (Finset.mem_range.mpr (by omega)))
  have hw : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ X^i := by
    intro i hi _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact hn i hi x
  rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_iteratedFDeriv_comp_le (contDiff_infty.mp hf n) (contDiff_infty.mp hg n) le_rfl x hv hw

end Periodic


namespace Periodic

def profileA (x : ℝ) := 1-angleCut x
def profileB (x : ℝ) := smoothTransition (-8*x-1)*smoothTransition (x+3)/x

theorem smoothA : ContDiff ℝ ∞ profileA := contDiff_const.sub angleCut_smooth

theorem compactA : HasCompactSupport profileA := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-1/8) (b:=1/8))
  intro x hx
  have hh : |x| < 1/8 := by
    by_contra! h
    exact hx (by rw [profileA,angleCut_one h,sub_self])
  simpa [neg_div] using abs_le.mp hh.le

theorem smoothB : ContDiff ℝ ∞ profileB := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ)/8 < 0)] with y hy
    rw [profileB,smoothTransition.zero_of_nonpos (show -8*y-1 ≤ 0 by linarith),zero_mul,zero_div]
  · have h : ContDiff ℝ ∞ (fun y : ℝ => smoothTransition (-8*y-1)*smoothTransition (y+3)) :=
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
    exact h.contDiffAt.div contDiffAt_id hx

theorem compactB : HasCompactSupport profileB := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-3) (b:=0))
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [profileB,smoothTransition.zero_of_nonpos (show x+3 ≤ 0 by linarith),
      mul_zero,zero_div])
  · by_contra! h
    exact hx (by rw [profileB,smoothTransition.zero_of_nonpos (show -8*x-1 ≤ 0 by linarith),
      zero_mul,zero_div])

theorem profileB_val {x : ℝ} (hx : -2 ≤ x) (hy : x ≤ -1/4) :
    profileB x * x = 1 := by
  rw [profileB,smoothTransition.one_of_one_le (show 1 ≤ -8*x-1 by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ x+3 by linarith),one_mul,
    div_mul_cancel₀ _ (by linarith)]

theorem cos_deriv (n : ℕ) :
    iteratedDeriv n cos = fun x => cos (x+n*(π/2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [deriv_comp_add_const,Real.deriv_cos,Nat.cast_succ,add_mul,one_mul,
      ← add_assoc,Real.cos_add_pi_div_two]

def trig (a b x : ℝ) := b+a*cos x
theorem smooth_trig (a b : ℝ) : ContDiff ℝ ∞ (trig a b) :=
  contDiff_const.add (contDiff_const.mul Real.contDiff_cos)

theorem per_trig (a b : ℝ) : Function.Periodic (trig a b) (2*π) := by
  intro t
  rw [trig,trig,Real.cos_add_two_pi]

theorem trig_deriv (a b X : ℝ) (hx : 1 ≤ X) (ha : |a| ≤ X) (i : ℕ) (hi : 1 ≤ i) (x : ℝ) :
    |iteratedDeriv i (trig a b) x| ≤ X^i := by
  unfold trig
  rw [iteratedDeriv_const_add hi,iteratedDeriv_const_mul ((contDiff_infty.mp
    (show ContDiff ℝ ∞ cos from Real.contDiff_cos) i).contDiffAt (x:=x)),cos_deriv,abs_mul]
  exact ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ha).trans
    (le_self_pow₀ hx (by omega))

theorem active {K C : ℝ} {n : ℕ} {p : ℝ × ℝ} (hk : 0 < K) (hl : K/2 ≤ n)
    (hu : (n:ℝ) ≤ K) (hp : band p) :
    ∀ t ∈ tsupport (profileA ∘ trig (C/K) 0),
      let g := trig (C/K*exp (center p)) (-(n:ℝ)/K) t
      profileB g * g = 1 := by
  have ht : tsupport (profileA ∘ trig (C/K) 0) ⊆ {t | |trig (C/K) 0 t| ≤ 1/8} := by
    refine closure_minimal ?_ (isClosed_le (smooth_trig _ _).continuous.abs continuous_const)
    intro t h
    show |trig (C/K) 0 t| ≤ 1/8
    by_contra! h'
    exact h (by rw [Function.comp_apply,profileA,angleCut_one h'.le,sub_self])
  intro t ht'
  have hr : |trig (C/K) 0 t| ≤ 1/8 := ht ht'
  rw [trig,zero_add] at hr
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hr).1 (Real.exp_pos (center p)).le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hr).2 (Real.exp_pos (center p)).le
  have hl' : -(n:ℝ)/K ≤ -1/2 := (div_le_iff₀ hk).mpr (by linarith)
  have hu' : -1 ≤ -(n:ℝ)/K := (le_div_iff₀ hk).mpr (by linarith)
  apply profileB_val <;> unfold trig <;> linarith [center_le hp]

theorem wave_per (C A B : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    Function.Periodic (fun t => Saddle.wave (phase C A B t n p)) (2*π) := by
  intro t
  have he : phase C A B (t+2*π) n p = phase C A B t n p + -(n*(2*π)) := by
    rw [phase,phase,Real.sin_add_two_pi]; ring
  dsimp only
  rw [he,Saddle.wave_add]
  have hz : Saddle.wave (-(n*(2*π))) = 1 := by
    rw [Saddle.wave]
    push_cast
    rw [neg_mul,mul_assoc,Complex.exp_neg,Complex.exp_nat_mul_two_pi_mul_I,inv_one]
  rw [hz,mul_one]

theorem wave_diff (C A B K : ℝ) (n : ℕ) (p : ℝ × ℝ) (hk : 0 < K) (x : ℝ) :
    HasDerivAt (fun t => Saddle.wave (phase C A B t n p))
      (((K:ℂ)*Complex.I) * ((trig (C/K*exp (center p)) (-(n:ℝ)/K) x : ℝ):ℂ)
        * Saddle.wave (phase C A B x n p)) x := by
  have hd := ((((((Real.hasDerivAt_sin x).const_mul C).mul_const (exp (center p))).sub_const
    (A*exp p.1)).sub_const (B*exp p.2)).sub ((hasDerivAt_id' x).const_mul (n:ℝ)))
  have hd' := (hd.ofReal_comp.mul_const Complex.I).cexp
  have hn : (K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  unfold Saddle.wave phase trig
  convert hd' using 1
  push_cast
  field_simp
  ring

end Periodic


open Periodic

theorem angle_ibp_scale {K C : ℝ} (hk : 4 ≤ K) (h : C ≤ 4*π*K^(3/2:ℝ)) :
    1 ≤ 8*π*K^(1/2:ℝ) ∧ 2*(C/K) ≤ 8*π*K^(1/2:ℝ) := by
  have hp : 0 < K := by linarith
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi])
      (Real.one_le_rpow (by linarith) (by norm_num))
  · rw [← mul_div_assoc,div_le_iff₀ hp,mul_assoc (8*π),← Real.rpow_add_one hp.ne',
      show (1:ℝ)/2+1 = 3/2 by norm_num]
    linarith

theorem angle_ibp_exponent (K s : ℝ) (m : ℕ) (hk : 4 ≤ K) (hm : 2*s ≤ m) :
    (8*π*K^(1/2:ℝ)/K)^m ≤ (8*π)^m*K^(-s) := by
  have hp : 0 < K := by linarith
  rw [mul_div_assoc,← Real.rpow_sub_one hp.ne',mul_pow,← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ K) (by linarith)) (by positivity)

set_option maxHeartbeats 800000 in
theorem angle_decay {s : ℝ} (_hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ K C A B : ℝ, ∀ n : ℕ, ∀ p : ℝ × ℝ,
      4 ≤ K → K/2 ≤ (n:ℝ) → (n:ℝ) ≤ K → 0 < C → C ≤ 4*π*K^(3/2:ℝ) →
      band p →
      ‖∫ t in -π..π, ((1-angleCut (C*cos t/K):ℝ):ℂ)*Saddle.wave (phase C A B t n p)‖ ≤
      D*K^(-s) := by
  obtain ⟨D,hD⟩ := Periodic.profile profileA smoothA compactA
  obtain ⟨E,hE⟩ := Periodic.profile profileB smoothB compactB
  obtain ⟨m,hm⟩ := exists_nat_gt (2*s)
  obtain ⟨L,hL,h⟩ := repeated m D E
  refine ⟨L*(8*π)^m,by positivity,?_⟩
  intro K C A B n p hk hl hu hc hC hp
  have hk' : 0 < K := by linarith
  let X := 8*π*K^(1/2:ℝ)
  let a := profileA ∘ trig (C/K) 0
  let g := trig (C/K*exp (center p)) (-(n:ℝ)/K)
  obtain ⟨hx,hcx⟩ := angle_ibp_scale hk hC
  have hq : 0 < C/K := by positivity
  have hf : |C/K| ≤ X := by rw [abs_of_pos hq]; exact (by unfold X; linarith)
  have hg : |C/K*exp (center p)| ≤ X := by
    rw [abs_of_pos (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (center_le hp) hq.le).trans hcx
  have ht := h K X a (profileB ∘ g) g (fun t => Saddle.wave (phase C A B t n p))
    hk' (zero_lt_one.trans_le hx)
    (smoothA.comp (smooth_trig _ _)) (smoothB.comp (smooth_trig _ _))
    (fun x => congrArg profileA (per_trig _ _ x)) (fun x => congrArg profileB (per_trig _ _ x))
    (wave_per C A B n p) (smooth_trig _ _).continuous
    (Periodic.wave_diff C A B K n p hk') (fun _ => Saddle.wave_norm _)
    (active hk' hl hu hp)
    (hD _ X (smooth_trig _ _) (trig_deriv _ _ _ hx hf))
    (hE _ X (smooth_trig _ _) (trig_deriv _ _ _ hx hg))
  have he (t : ℝ) : a t = 1 - angleCut (C*cos t/K) := by
    simp only [a,Function.comp_apply,profileA,trig,zero_add,div_mul_eq_mul_div]
  rw [mul_assoc L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (angle_ibp_exponent K s m hk hm.le) hL.le)
  simpa only [osc,he] using ht

end QuadraticTwists.Frequency
