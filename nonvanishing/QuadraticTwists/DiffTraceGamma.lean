import QuadraticTwists.DiffTraceZeta
import QuadraticTwists.DiffTracePairing
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The archimedean normalization of §21.1. The only external input is
the compact-shift version of the classical Stirling ratio asymptotic. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Filter Topology

def ratio (x : ℝ) (s : ℂ) :=
  Complex.Gamma (x+s) / Complex.Gamma x * Complex.exp (-(Real.log x : ℂ)*s)

/-- Classical uniform Stirling formula on the bounded shifts |s|≤1. -/
def StirlingRatio : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ s : ℂ, ‖s‖ ≤ 1 → ‖ratio x s - 1‖ < ε

/-- D_K(z/T), with the positive real base power written using exp. -/
def arch (K q T : ℝ) (z : ℂ) :=
  Complex.exp ((Real.log (q/(2*Real.pi)) : ℂ)*(z/T)) *
    (Complex.Gamma (((K/2:ℝ):ℂ)+z/T) / Complex.Gamma ((K/2:ℝ):ℂ))

theorem arch_eq {K q T : ℝ} (hK : 0 < K) (hq : 0 < q)
    (ht : T = Real.log (K*q)) (ht' : T ≠ 0) (z : ℂ) :
    arch K q T z = Complex.exp z *
      (ratio (K/2) (z/T) * Complex.exp (-(Real.log (4*Real.pi):ℂ)*(z/T))) := by
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast ht'
  have he : (Real.log (q/(2*Real.pi)):ℂ) =
      T - (Real.log (K/2) : ℂ) - (Real.log (4*Real.pi):ℂ) := by
    rw [ht,Real.log_div hq.ne' (by positivity),Real.log_div hK.ne' (by positivity),
      Real.log_mul hK.ne' hq.ne',
      show (4:ℝ)*Real.pi = 2*(2*Real.pi) by ring,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 2 * Real.pi ≠ 0)]
    push_cast
    ring
  unfold arch ratio
  rw [he,show ((T:ℂ) - (Real.log (K/2) : ℂ) - (Real.log (4*Real.pi):ℂ))*(z/T) =
      z + -(Real.log (K/2):ℂ)*(z/T) + -(Real.log (4*Real.pi):ℂ)*(z/T) by
          field_simp; ring, Complex.exp_add,Complex.exp_add]
  ring

theorem scaled_norm {T : ℝ} (ht : 1 ≤ T) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) :
    ‖z/T‖ ≤ 1/T ∧ ‖z/T‖ ≤ 1 := by
  have ht' : 0 < T := by linarith
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ht'.le]
  have h : ‖z‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hz).le
  exact ⟨div_le_div_of_nonneg_right h ht'.le,(div_le_one ht').mpr (h.trans ht)⟩

theorem arch_diff {K q T : ℝ} (hK : 2 < K) (ht : 1 ≤ T) :
    DifferentiableOn ℂ (arch K q T) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  have hs : 0 < (((K/2:ℝ):ℂ)+z/T).re := by
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith [(scaled_norm ht hz).2,Complex.abs_re_le_norm (z/T), neg_le_abs (z/T).re]
  have hg := Complex.differentiableAt_Gamma (((K/2:ℝ):ℂ)+z/T) (by
    intro m h
    rw [h,Complex.neg_re,Complex.natCast_re] at hs
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  apply DifferentiableAt.differentiableWithinAt
  unfold arch
  refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.div_const ?_ _)
  exact hg.comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => ((K/2:ℝ):ℂ)+w/T) z)

theorem jet_exp : jet Complex.exp = ec 1 := by
  have h (i : ℕ) : iteratedDeriv i Complex.exp = Complex.exp := by
    induction i with
    | zero => simp
    | succ i ih => rw [iteratedDeriv_succ,ih,Complex.deriv_exp]
  funext i; simp [jet,h,ec]

variable {T K : ℕ → ℝ} {q : ℕ → ℕ}
theorem gamma_limit (st : StirlingRatio) (hk : Tendsto K atTop atTop)
    (ht : Tendsto T atTop atTop)
    (he : ∀ᶠ n in atTop, 0 < q n ∧ T n = Real.log (K n * q n)) :
    converges (fun n => jet (arch (K n) (q n) (T n))) (ec 1) := by
  rw [← jet_exp]
  refine jet_limit ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let G (w : ℂ × ℂ) := w.1 * Complex.exp (-(Real.log (4*Real.pi):ℂ)*w.2)
    have hc : ContinuousAt G (1,0) := by unfold G; fun_prop
    obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp hc (ε/Real.exp 1) (by positivity)
    filter_upwards [hk.eventually (eventually_gt_atTop 0),he,ht.eventually (eventually_ge_atTop 1),
      (hk.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually (st δ hδ),
      ht.inv_tendsto_atTop.eventually (gt_mem_nhds hδ)] with n hn hn' ht' hr hd
    intro z hz
    have hT : 0 < T n := by linarith
    obtain ⟨hs,hs'⟩ := scaled_norm ht' hz
    rw [one_div] at hs
    have hb := @hg (ratio (K n/2) (z/T n), z/T n) (by
      rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_zero_right]
      exact ⟨show ‖ratio (K n/2) (z/T n) - 1‖ < δ from hr (z/T n) hs',hs.trans_lt hd⟩)
    have h0 : G (1,0) = 1 := by simp [G]
    rw [h0,dist_eq_norm,lt_div_iff₀ (by positivity),mul_comm] at hb
    rw [dist_comm,dist_eq_norm,arch_eq hn (by exact_mod_cast hn'.1) hn'.2 hT.ne',
      ← mul_sub_one, norm_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hb
    rw [Complex.norm_exp, Real.exp_le_exp]
    exact (Complex.re_le_norm z).trans (by simpa using (Metric.mem_ball.mp hz).le)
  · filter_upwards [hk.eventually (eventually_gt_atTop 2),ht.eventually (eventually_ge_atTop 1)]
      with n hn hn' using arch_diff hn hn'

theorem factors_limit (st : StirlingRatio) (hk : Tendsto K atTop atTop)
    (he : ∀ᶠ n in atTop, 0 < q n ∧ T n = Real.log (K n * q n)) :
    Tendsto T atTop atTop ∧
      converges (fun n => jet (arch (K n) (q n) (T n))) (ec 1) ∧
      converges (fun n => jet (stripped (q n) (T n))) delta := by
  have ht : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_log_atTop.comp hk)
    filter_upwards [hk.eventually (eventually_gt_atTop 0),he] with n hn he'
    rw [he'.2]
    exact Real.log_le_log hn (le_mul_of_one_le_right hn.le (by exact_mod_cast he'.1))
  refine ⟨ht,gamma_limit st hk ht he,zeta_limit ht ?_⟩
  filter_upwards [hk.eventually (eventually_gt_atTop 1),he] with n hn he'
  have hk' : 0 < K n := by linarith
  have hq := he'.1
  rw [he'.2,Real.exp_log (by positivity)]
  exact ⟨hq.ne',le_mul_of_one_le_left (by positivity) hn.le⟩

end QuadraticTwists.DiffTrace
