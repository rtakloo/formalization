import QuadraticTwists.AngleDecay

/-! # Removing the high angular frequencies
This cutoff is one when |C cos t| ≤ 4K. Its complementary
amplitude is supported where the phase derivative is at least K
in absolute value, with either sign of the cosine.
-/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Filter Topology MeasureTheory
open scoped ContDiff

def highCut (x : ℝ) := 1 - angleCut (x/64)

theorem highCut_bounds (x : ℝ) : 0 ≤ highCut x ∧ highCut x ≤ 1 := by
  obtain ⟨hl,hu⟩ := angleCut_bounds (x/64)
  unfold highCut
  constructor <;> linarith

theorem highCut_smooth : ContDiff ℝ ∞ highCut :=
  contDiff_const.sub (angleCut_smooth.comp (contDiff_id.div_const _))

theorem highCut_continuous : Continuous highCut := highCut_smooth.continuous

theorem highCut_one {x : ℝ} (hx : |x| ≤ 4) : highCut x = 1 := by
  have h : |x/64| ≤ 1/16 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 64)]; linarith
  rw [highCut,angleCut_zero h,sub_zero]

theorem highCut_zero {x : ℝ} (hx : 8 ≤ |x|) : highCut x = 0 := by
  have h : 1/8 ≤ |x/64| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 64)]; linarith
  rw [highCut,angleCut_one h,sub_self]

namespace Periodic

def highA (x : ℝ) := 1-highCut x
def highB (x : ℝ) := angleCut x / x

theorem highA_smooth : ContDiff ℝ ∞ highA := contDiff_const.sub highCut_smooth

theorem highB_smooth : ContDiff ℝ ∞ highB := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/16))] with y hy
    rw [highB,angleCut_zero (show |y| ≤ 1/16 from le_of_lt hy),zero_div]
  · exact angleCut_smooth.contDiffAt.div contDiffAt_id hx

theorem highB_val {x : ℝ} (hx : 1 ≤ |x|) : highB x * x = 1 := by
  rw [highB,angleCut_one (show 1/8 ≤ |x| by linarith),
    div_mul_cancel₀ _ (abs_pos.mp (by linarith))]

/-- On the tail the amplitude is constant and the reciprocal is 1/x.
Both cases are included by allowing an arbitrary natural exponent. -/
theorem power_tail {f : ℝ → ℝ} (m : ℕ) (hf : ∀ x, 8 < |x| → f x = 1 / x^m)
    (i : ℕ) : ∃ (n : ℕ) (c : ℝ), ∀ x, 8 < |x| → iteratedDeriv i f x = c / x^n := by
  induction i with
  | zero =>
    exact ⟨m,1,by simpa using hf⟩
  | succ i ih =>
    obtain ⟨n,c,hn⟩ := ih
    refine ⟨n+1,-(n:ℝ)*c,?_⟩
    intro x hx
    have hp : x ≠ 0 := abs_pos.mp (by linarith)
    have h : iteratedDeriv i f =ᶠ[𝓝 x] (fun y => c / y^n) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact hn y hy
    rw [iteratedDeriv_succ,h.deriv_eq]
    have hd := ((hasDerivAt_const x c).div ((hasDerivAt_id' x).pow n) (pow_ne_zero n hp)).deriv
    rw [hd]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ x (n+1),pow_succ x n]
      field_simp
      ring

theorem power_bound {f : ℝ → ℝ} (m : ℕ) (hf : ∀ x, 8 < |x| → f x = 1 / x^m)
    (hs : ContDiff ℝ ∞ f) (i : ℕ) : ∃ L : ℝ, ∀ x, ‖iteratedDeriv i f x‖ ≤ L := by
  obtain ⟨n,c,hn⟩ := power_tail m hf i
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=(-8:ℝ)) (b:=8)).exists_bound_of_continuousOn
    ((contDiff_infty.mp hs i).continuous_iteratedDeriv i le_rfl).continuousOn
  refine ⟨max L |c|,?_⟩
  intro x
  by_cases hx : 8 < |x|
  · rw [hn x hx,Real.norm_eq_abs,abs_div,abs_pow]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ |x|))).trans (le_max_right _ _)
  exact (hL x (abs_le.mp (le_of_not_gt hx))).trans (le_max_left _ _)


theorem high_profile (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (ht : ∀ x, 8 < |x| → f x = 1 / x^m) :
    ∃ D : ℕ → ℝ, ∀ (g : ℝ → ℝ) (X : ℝ), ContDiff ℝ ∞ g →
    (∀ i : ℕ, 1 ≤ i → ∀ x, |iteratedDeriv i g x| ≤ X^i) → Norms (f ∘ g) D X := by
  choose L hL using power_bound m ht hf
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

theorem high_active {K C : ℝ} {n : ℕ} {p : ℝ × ℝ} (hk : 0 < K)
    (hu : (n:ℝ) ≤ K) (hp : band p) :
    ∀ t ∈ tsupport (highA ∘ trig (C/K) 0),
      let g := trig (C/K*exp (center p)) (-(n:ℝ)/K) t
      highB g * g = 1 := by
  have ht : tsupport (highA ∘ trig (C/K) 0) ⊆ {t | 4 ≤ |trig (C/K) 0 t|} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (smooth_trig _ _).continuous.abs)
    intro t h
    show 4 ≤ |trig (C/K) 0 t|
    by_contra! h'
    exact h (by rw [Function.comp_apply,highA,highCut_one h'.le,sub_self])
  intro t ht'
  have hr : 4 ≤ |trig (C/K) 0 t| := ht ht'
  rw [trig,zero_add] at hr
  have hl : 1/2 ≤ exp (center p) := by
    have h : min p.1 p.2 ≤ center p := by
      unfold center
      linarith [min_le_left p.1 p.2,min_le_right p.1 p.2]
    exact le_trans (by rw [min_def]; split; exact hp.1; exact hp.2.2.1) (Real.exp_le_exp.mpr h)
  have hmain := mul_le_mul hr hl (by norm_num) (abs_nonneg _)
  have hu' : |-(n:ℝ)/K| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hk,div_le_iff₀ hk,one_mul]
    exact hu
  apply highB_val
  rw [trig,mul_right_comm (C/K) (exp (center p)) (cos t)]
  have ht'' := abs_sub_abs_le_abs_sub ((C/K*cos t)*exp (center p)) (-(-(n:ℝ)/K))
  rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_neg (- (n:ℝ)/K),sub_neg_eq_add,add_comm] at ht''
  linarith

end Periodic

open Periodic

set_option maxHeartbeats 800000 in
theorem high_decay {s : ℝ} (_hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ K C A B : ℝ, ∀ n : ℕ, ∀ p : ℝ × ℝ,
      4 ≤ K → K/2 ≤ (n:ℝ) → (n:ℝ) ≤ K → 0 < C → C ≤ 4*π*K^(3/2:ℝ) →
      band p →
      ‖∫ t in -π..π, ((1-highCut (C*cos t/K):ℝ):ℂ)*Saddle.wave (phase C A B t n p)‖ ≤
      D*K^(-s) := by
  obtain ⟨D,hD⟩ := high_profile highA highA_smooth 0 (fun x hx => by
    simp [highA,highCut_zero hx.le])
  obtain ⟨E,hE⟩ := high_profile highB highB_smooth 1 (fun x hx => by
    rw [highB,angleCut_one (show 1/8 ≤ |x| by linarith),pow_one])
  obtain ⟨m,hm⟩ := exists_nat_gt (2*s)
  obtain ⟨L,hL,h⟩ := repeated m D E
  refine ⟨L*(8*π)^m,by positivity,?_⟩
  intro K C A B n p hk _ hu hc hC hp
  have hk' : 0 < K := by linarith
  let X := 8*π*K^(1/2:ℝ)
  let a := highA ∘ trig (C/K) 0
  let g := trig (C/K*exp (center p)) (-(n:ℝ)/K)
  obtain ⟨hx,hcx⟩ := angle_ibp_scale hk hC
  have hq : 0 < C/K := by positivity
  have hf : |C/K| ≤ X := by rw [abs_of_pos hq]; exact (by unfold X; linarith)
  have hg : |C/K*exp (center p)| ≤ X := by
    rw [abs_of_pos (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (center_le hp) hq.le).trans hcx
  have ht := h K X a (highB ∘ g) g (fun t => Saddle.wave (phase C A B t n p))
    hk' (zero_lt_one.trans_le hx)
    (highA_smooth.comp (smooth_trig _ _)) (highB_smooth.comp (smooth_trig _ _))
    (fun x => congrArg highA (per_trig _ _ x)) (fun x => congrArg highB (per_trig _ _ x))
    (wave_per C A B n p) (smooth_trig _ _).continuous
    (Periodic.wave_diff C A B K n p hk') (fun _ => Saddle.wave_norm _)
    (high_active hk' hu hp)
    (hD _ X (smooth_trig _ _) (trig_deriv _ _ _ hx hf))
    (hE _ X (smooth_trig _ _) (trig_deriv _ _ _ hx hg))
  have he (t : ℝ) : a t = 1 - highCut (C*cos t/K) := by
    simp only [a,Function.comp_apply,highA,trig,zero_add,div_mul_eq_mul_div]
  rw [mul_assoc L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (angle_ibp_exponent K s m hk hm.le) hL.le)
  simpa only [osc,he] using ht

end QuadraticTwists.Frequency
