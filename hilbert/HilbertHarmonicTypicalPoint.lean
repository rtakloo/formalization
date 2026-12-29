import HilbertMollifierFullEvent
import QuadraticTwists.TiltMarkov

/-! §28, lines 6655–6667. The typical points in the proof of (smallabs)
with the manuscript's radius r_K = min(h(K)/2, R₀^(1/6)), R₀ = log log K
and J = ⌈R₀²⌉. On |S| ≤ r_K √R₀ one has log F_J(S) = S + O(S²/J) with
S²/J ≤ R₀^(−2/3), whence H⁻¹|M₀| b ≪ R₀⁵ exp(−(h − r_K)√R₀) = o(1),
uniformly in the point. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology QuadraticTwists.Typical

theorem amp_log_typical {J : ℕ} {s : ℝ} (hJ : 0 < J) (hs : 2*|s| ≤ J) :
    0 < amp J s ∧ |Real.log (amp J s) - s| ≤ 2*s^2/J := by
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  have hx : |s/J| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  have h1 : 0 < 1 + s/J := by linarith [(abs_le.mp hx).1]
  have key := Real.abs_log_sub_add_sum_range_le (x := -(s/J)) (by rw [abs_neg]; linarith) 1
  rw [Finset.sum_range_one,abs_neg,sub_neg_eq_add] at key
  have key' : |Real.log (1+s/J) - s/J| ≤ |s/J|^2/(1-|s/J|) := by
    refine le_of_eq_of_le (congrArg abs ?_) key
    norm_num
    ring
  have bound : |s/J|^2/(1-|s/J|) ≤ 2*|s/J|^2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg |s/J|]
  refine ⟨pow_pos h1 J,?_⟩
  rw [amp,Real.log_pow]
  have e : (J:ℝ) * Real.log (1+s/J) - s = J * (Real.log (1+s/J) - s/J) := by
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  rw [e,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (key'.trans bound) hp.le).trans_eq ?_
  rw [sq_abs]
  field_simp
  ring

theorem typical_radius_log {R r s : ℝ} (hR : 2 ≤ R)
    (hr : r ≤ R^(1/6:ℝ)) (hs : |s| ≤ r*√R) :
    0 < amp ⌈R^2⌉₊ s ∧ |Real.log (amp ⌈R^2⌉₊ s) - s| ≤ 2*R^(-(2/3):ℝ) := by
  have hR0 : 0 < R := by linarith
  have hJ : R^2 ≤ (⌈R^2⌉₊:ℝ) := Nat.le_ceil _
  have hJ0 : 0 < ⌈R^2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hs' : |s| ≤ R^(2/3:ℝ) := by
    refine hs.trans ((mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hR0]
    norm_num
  have h23 : R^(2/3:ℝ) ≤ R := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) (by norm_num : (2/3:ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  obtain ⟨hpos,hlog⟩ := amp_log_typical (J := ⌈R^2⌉₊) (s := s) hJ0 (by nlinarith)
  refine ⟨hpos,hlog.trans ?_⟩
  have hsq : s^2 ≤ R^(4/3:ℝ) := by
    have e : (R^(2/3:ℝ))^2 = R^(4/3:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hR0.le]
      norm_num
    rw [← e,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs' 2
  have hdiv : 2*s^2/(⌈R^2⌉₊:ℝ) ≤ 2*R^(4/3:ℝ)/R^2 :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) hJ
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc,← Real.rpow_two,← Real.rpow_sub hR0]
  norm_num

theorem typical_point_bound {R r s M H t h c : ℝ} (hR : 2 ≤ R)
    (hr : r ≤ R^(1/6:ℝ)) (hs : |s| ≤ r*√R) (ht : 0 < t) (hc : 0 < c)
    (hH : c*t^2 ≤ H) (hM : |M * amp ⌈R^2⌉₊ s| ≤ t^3 * R^5) :
    |M| * (Real.exp (-h*√R)/t) / H ≤
      Real.exp 2 / c * (R^5 * Real.exp (-(h-r)*√R)) := by
  obtain ⟨hpos,hlog⟩ := typical_radius_log hR hr hs
  have hR0 : 0 < R := by linarith
  have hone : R^(-(2/3):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hlow : Real.exp (-(r*√R+2)) ≤ amp ⌈R^2⌉₊ s := by
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp hlog).1,(abs_le.mp hs).1]
  rw [abs_mul,abs_of_pos hpos] at hM
  have hMb : |M| ≤ t^3 * R^5 * Real.exp (r*√R+2) := by
    have h1 := (mul_le_mul_of_nonneg_left hlow (abs_nonneg M)).trans hM
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (r*√R+2)).le
    rwa [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at h2
  have hct : 0 < c*t^2 := by positivity
  have hH0 : 0 < H := hct.trans_le hH
  have he : Real.exp 2 * Real.exp (-(h-r)*√R) = Real.exp (r*√R+2) * Real.exp (-h*√R) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hq : 0 ≤ Real.exp (-h*√R)/t := div_nonneg (Real.exp_pos _).le ht.le
  calc |M| * (Real.exp (-h*√R)/t) / H
      ≤ t^3 * R^5 * Real.exp (r*√R+2) * (Real.exp (-h*√R)/t) / H :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMb hq) hH0.le
    _ ≤ t^3 * R^5 * Real.exp (r*√R+2) * (Real.exp (-h*√R)/t) / (c*t^2) :=
        div_le_div_of_nonneg_left (by positivity) hct hH
    _ = Real.exp 2 / c * (R^5 * Real.exp (-(h-r)*√R)) := by
        rw [show Real.exp 2 / c * (R^5 * Real.exp (-(h-r)*√R)) =
          R^5 * (Real.exp 2 * Real.exp (-(h-r)*√R)) / c by ring,he]
        field_simp
        ring

theorem typical_radius_decay {h R : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hR : Tendsto R atTop atTop) :
    let r := fun n => min (h n/2) (R n^(1/6:ℝ))
    (∀ᶠ n in atTop, 0 < r n) ∧
    Tendsto (fun n => R n^5 * Real.exp (-(h n - r n)*√(R n))) atTop (𝓝 0) := by
  intro r
  constructor
  · filter_upwards [hh.eventually (eventually_gt_atTop 0),
      hR.eventually (eventually_gt_atTop 0)] with n h1 h2
    exact lt_min (by linarith) (Real.rpow_pos_of_pos h2 _)
  have hx : Tendsto (fun n => √(R n)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hR
  have hg := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [hR.eventually (eventually_ge_atTop 0)] with n hn
    positivity
  · filter_upwards [hR.eventually (eventually_ge_atTop 0),
      hh.eventually (eventually_ge_atTop 2)] with n hn h2
    have e : R n^5 = √(R n)^10 := by
      rw [show (10:ℕ) = 2*5 by norm_num,pow_mul,Real.sq_sqrt hn]
    have hr : r n ≤ h n/2 := min_le_left _ _
    simp only [Function.comp_apply]
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [Real.sqrt_nonneg (R n)]

theorem typical_point_small {K h : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (hh : Tendsto h atTop atTop) {c : ℝ} (hc : 0 < c) :
    let R := fun n => Real.log (Real.log (K n))
    let r := fun n => min (h n/2) (R n^(1/6:ℝ))
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ᶠ n in atTop, 0 < r n) ∧
    ∀ᶠ n in atTop, ∀ s M H : ℝ, |s| ≤ r n * √(R n) →
      |M * amp ⌈R n^2⌉₊ s| ≤ √(Real.log (K n))^3 * R n^5 →
      c * Real.log (K n) ≤ H →
      |M| * centralThreshold (K n) (h n) / H ≤ e n := by
  intro R r
  have hl : Tendsto (fun n => Real.log (K n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hR : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp hl
  obtain ⟨hpos,hdec⟩ := typical_radius_decay hh hR
  refine ⟨fun n => Real.exp 2 / c * (R n^5 * Real.exp (-(h n - r n)*√(R n))),?_,hpos,?_⟩
  · simpa only [mul_zero] using hdec.const_mul (Real.exp 2 / c)
  filter_upwards [hR.eventually (eventually_ge_atTop 2),hl.eventually (eventually_gt_atTop 0)]
    with n hn hln s M H hs hM hH
  have ht : 0 < √(Real.log (K n)) := Real.sqrt_pos.mpr hln
  exact typical_point_bound hn (min_le_right _ _) hs ht hc
    (by rwa [Real.sq_sqrt hln.le]) hM

end QuadraticTwists.Hilbert.Hecke
