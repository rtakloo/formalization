import QuadraticTwists.LogUpper
import QuadraticTwists.NormalizerGrowth

/-! # Conductor losses on the Gaussian scale in §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError Transfer MeasureTheory Finset Real ShortGaussian Filter Topology Typical Gaussian

theorem log_budget {T C : ℝ} (hT : 0 < T) (hC : 0 < C) :
    ∀ᶠ k in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ T * log k →
      C * Harmonic.ℒ u ≤ exp (root k) := by
  have ht := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).tendsto_div_nhds_zero.comp
    B_top).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  have hu := ((tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp B_top).eventually
    (eventually_ge_atTop (2*log (2*C)))
  filter_upwards [ht, hu, B_top.eventually (eventually_ge_atTop (1+log T)),
    B_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop (1:ℝ)] with k hk hc hb h₁ h₂
  intro u hu h
  have hl := log_le_log (zero_lt_one.trans_le hu) h
  rw [log_mul hT.ne' (log_pos h₂).ne'] at hl
  have he : Harmonic.ℒ u ≤ 2*B k := by unfold Harmonic.ℒ; unfold B at *; linarith
  refine (mul_le_mul_of_nonneg_left he hC.le).trans ?_
  rw [← mul_assoc,mul_comm C,← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) (by positivity),log_exp]
  change log (B k) / root k < 1/2 at hk
  change 2*log (2*C) ≤ root k at hc
  linarith [(div_lt_iff₀ (show 0 < root k by unfold root; positivity)).mp hk]

variable (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
include E hp hd hm hw hq

theorem moving_factor :
    ∀ᶠ k in atTop, exp (-root (K (J k))) ≤ factor (J k) P := by
  obtain ⟨A,hA,hP⟩ := E
  obtain ⟨T,hT,hb⟩ := budget_growth J P hd hm hw hq
  have hc := zero_lt_one.trans_le (HarmonicBox.budget_ge hA)
  filter_upwards [hb,hw.eventually (log_budget hT (mul_pos hc (exp_pos 4)))] with k hk hl
  let Q := box (J k) P 1
  have hu := budget_one (J k) P
  have ht := HarmonicBox.mertens_of_standard Q hp hA hP hu
  have he := (HarmonicBox.estimate Q hp ht (budget_bound _ _)).2
  have hv : 0 < Harmonic.ℒ (budget (J k) P) :=
    add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hu)
  rw [exp_neg,← one_div]
  exact (one_div_le_one_div_of_le (by positivity) (hl _ hu hk)).trans he

theorem excluded_reciprocals :
    ∀ᶠ k in atTop, (∑ p ∈ forbidden (J k) P, 1/(p:ℝ)) ≤ root (K (J k)) := by
  filter_upwards [moving_factor J P E hp hd hm hw hq] with k hk
  rw [← neg_le_neg_iff,← exp_le_exp,← sum_neg_distrib,Real.exp_sum]
  refine hk.trans (prod_le_prod ?_ ?_)
  · intro p h
    have hl := HarmonicBox.prime_forbidden (box (J k) P 1) hp h
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hl)
  · intro p _
    linarith [add_one_le_exp (-(1/(p:ℝ)))]

end QuadraticTwists.Arithmetic.Joint.LogTilt
