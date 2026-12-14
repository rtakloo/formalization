import QuadraticTwists.MovingGaussian
import QuadraticTwists.LinearWick

/-! # Uniform harmonic error on the short-prime scale (§18) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Transfer Gaussian
open LinearGaussian

theorem band_room : ∀ᶠ k in atTop, exp (2*root k) ≤ exp (-root k) * log (Y k) := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp B_top
  filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_gt_atTop (1:ℝ),
    B_top.eventually (eventually_ge_atTop 0)] with k hk hl hb
  have he : root k ^ 4 = B k := by
    rw [root,← rpow_mul_natCast hb]
    norm_num
  have hh : 4*root k ≤ B k := by
    rw [← he]
    nlinarith [show 4 ≤ root k ^ 2 by nlinarith, sq_nonneg (root k ^ 2 - 2)]
  rw [Y,log_rpow (zero_lt_one.trans hl),← exp_log (log_pos hl)]
  change exp (2*root k) ≤ exp (-root k) * (exp (-root k) * exp (B k))
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha

omit ha in
theorem moving_band :
    ∀ᶠ k in atTop, let A := box (J k) P a
      ∃ e : ℝ, 0 ≤ e ∧ PrimeSum.Harmonic A e ∧ 0 ≤ A.c ∧
        e ≤ A.c * log (Y (K (J k))) := by
  obtain ⟨T,hT,hu⟩ := budget_growth J P hd hm hw hq
  have hf := moving_factor J P E hp hd hm hw hq
  obtain ⟨m,h₁,h₂⟩ := E
  let C := Harmonic.K (HarmonicBox.budget m)
  have hc : 0 < C := by
    have ht := zero_lt_one.trans_le (HarmonicBox.budget_ge h₁)
    unfold C Harmonic.K
    positivity
  filter_upwards [hu,hf,hw.eventually band_room,hw.eventually (log_budget hT (sqrt_pos.mpr hc)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1))] with k h hfac hr hl hy
  intro A
  have hb := budget_one (J k) P
  have hh := HarmonicBox.mertens_of_standard A hp h₁ h₂ hb
  have he := (HarmonicBox.estimate A hp hh (budget_bound _ _)).1
  refine ⟨C * (Harmonic.ℒ (budget (J k) P))^2,by positivity,he,(exp_pos _).le.trans hfac,?_⟩
  have hn : 0 ≤ Harmonic.ℒ (budget (J k) P) := add_nonneg zero_le_one (log_nonneg hb)
  have hs := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hn) (hl _ hb h) 2
  rw [mul_pow,sq_sqrt hc.le,← exp_nat_mul,Nat.cast_ofNat] at hs
  exact hs.trans (hr.trans (mul_le_mul_of_nonneg_right hfac (log_nonneg hy)))

theorem moving_control (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      let A := box (J k) P a
      ∃ e : ℝ, 0 ≤ e ∧ PrimeSum.Harmonic A e ∧ 0 ≤ A.c ∧
        2^d * (A.c*log (Y (K (J k)))+2*e) / A.normalizer ≤ C * rate (K (J k)) := by
  have ht := (normalizers J P E hp hd hm ha hw hq).1
  refine ⟨2^d * 3 * (1/a+1),by positivity,?_⟩
  filter_upwards [moving_band J P (a := a) E hp hd hm hw hq,
    ht.eventually_lt_const (lt_add_one (1/a))] with k hk hl
  intro A
  obtain ⟨e,he,hh,hc,hu⟩ := hk
  refine ⟨e,he,hh,hc,?_⟩
  have hv : A.c*log (K (J k)) / A.normalizer ≤ 1/a+1 := hl.le
  have hn := A.normalizer_pos (valid _ _ ha)
  have hr : 0 < rate (K (J k)) := exp_pos _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ (2:ℝ)^d)) hn.le).trans ?_
  rw [Y,log_rpow (zero_lt_one.trans (weight_gt _))]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^d * 3)) hr.le)

end QuadraticTwists.Arithmetic.Joint.LogTilt
