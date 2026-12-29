import HilbertHarmonicAxisHecke
import Mathlib.Analysis.Analytic.OfScalars

/-! §22, v1 lines 5090–5093. Extract the coefficient of degree p*m in
q(z) from the classical Hecke law at p*z. This degree sees all translates
with the same phase and requires no choice of a p-th root. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Function.Periodic Filter Set FormalMultilinearSeries
open scoped NNReal Topology
local notation "I∞" => comap Complex.im atTop
set_option maxHeartbeats 1000000

def harmonicTaylor (f : ℂ → ℂ) (n : ℕ) :=
  (↑(Nat.factorial n) : ℂ)⁻¹ * iteratedDeriv n (cuspFunction 1 f) 0

theorem harmonic_taylor_positive (f : ℂ → ℂ) {m : ℕ} (hm : 0 < m) :
    harmonicTaylor f m = harmonicAxisPositive f m := by
  unfold harmonicAxisPositive harmonicQCoefficient
  rw [Nat.sub_add_cancel hm]
  rfl

theorem harmonic_taylor_expansion (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (hol : DifferentiableOn ℂ f {z | 0 < z.im}) (hz : ZeroAtFilter I∞ f)
    (z : ℂ) (h : 0 < z.im) :
    HasSum (fun n => harmonicTaylor f n * qParam 1 z ^ n) (f z) := by
  have hp : Function.Periodic f ((1:ℝ):ℂ) := by simpa
  have hq : qParam 1 z ∈ Metric.ball (0:ℂ) 1 := by
    simpa [Metric.mem_ball] using (norm_qParam_lt_iff (h:=1) one_pos 0 z).mpr h
  have hs := Complex.hasSum_taylorSeries_on_ball (harmonic_q_hol f per hol hz) hq
  rw [eq_cuspFunction one_ne_zero hp] at hs
  convert hs using 1
  funext n
  simp only [harmonicTaylor, smul_eq_mul, sub_zero]
  ring

theorem harmonic_translate_unique (a : ℕ → ℂ) (h0 : a 0 = 0)
    (hs : ∀ z : ℂ, 0 < z.im → HasSum (fun n => a n * qParam 1 z ^ n) 0) :
    a = 0 := by
  have h (x : ℂ) (hx : ‖x‖ < 1) : HasSum (fun n => a n * x^n) 0 := by
    by_cases h' : x = 0
    · subst x
      convert (hasSum_zero (β:=ℕ) (α:=ℂ)) using 1
      funext n
      cases n <;> simp [h0]
    have hi : 0 < (invQParam 1 x).im := by
      rw [← norm_qParam_lt_iff one_pos 0, qParam_right_inv one_ne_zero h']
      simpa using hx
    simpa only [qParam_right_inv one_ne_zero h'] using hs _ hi
  let t : ℝ≥0 := ⟨1/2, by norm_num⟩
  have ht : (t:ℝ) < 1 := by norm_num [t]
  have hpos : 0 < t := by exact_mod_cast (show (0:ℝ) < t by norm_num [t])
  have hh : HasFPowerSeriesAt (0 : ℂ → ℂ) (ofScalars ℂ a) 0 := by
    refine ⟨t, ?_, by positivity, ?_⟩
    · apply le_radius_of_summable_norm
      have hu := (h (↑(t:ℝ)) (by simpa using ht)).summable.norm
      simpa [ofScalars_norm, norm_mul, norm_pow] using hu
    · intro y hy
      have hy' : ‖y‖₊ < t := ENNReal.coe_lt_coe.mp (mem_emetric_ball_zero_iff.mp hy)
      simpa only [ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply] using
        h y (lt_trans (show ‖y‖ < (t:ℝ) from hy') ht)
  exact (ofScalars_series_eq_zero ℂ (c:=a)).mp hh.eq_zero

def harmonicInsertDegrees (p : ℕ) (a : ℕ → ℂ) (n : ℕ) :=
  if p ∣ n then a (n/p) else 0

theorem harmonic_dilate_sum (p : ℕ) (hp : 0 < p) (a : ℕ → ℂ) (z w : ℂ)
    (hs : HasSum (fun n => a n * qParam 1 (p*z)^n) w) :
    HasSum (fun n => harmonicInsertDegrees p a n * qParam 1 z ^ n) w := by
  have hi : Function.Injective (fun n : ℕ => p*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  refine (hi.hasSum_iff ?_).mp ?_
  · intro n hn
    have hd : ¬ p ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    simp [harmonicInsertDegrees, hd]
  · have he : qParam 1 (p*z) = qParam 1 z ^ p := by
      unfold qParam
      rw [← exp_nat_mul]
      congr 1
      ring
    convert hs using 1
    funext n
    simp [harmonicInsertDegrees, Nat.mul_div_cancel_left _ hp, he, pow_mul]

def harmonicTranslateAverage (p : ℕ) (a : ℕ → ℂ) (n : ℕ) :=
  (p:ℂ)⁻¹ * ∑ j ∈ Finset.range p, a n * qParam 1 ((j:ℂ)/p)^n

theorem harmonic_translate_multiple (p : ℕ) (hp : 0 < p) (a : ℕ → ℂ) (m : ℕ) :
    harmonicTranslateAverage p a (p*m) = a (p*m) := by
  have h (j : ℕ) : qParam 1 ((j:ℂ)/p)^p = 1 := by
    unfold qParam
    rw [← exp_nat_mul, ← exp_nat_mul_two_pi_mul_I j]
    congr 1
    have hne : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  have hne : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [harmonicTranslateAverage, pow_mul, h, hne]

def harmonicTranslateLaw (f : ℂ → ℂ) (p : ℕ) (d e : ℂ) : Prop :=
  ∀ w : ℂ, 0 < w.im →
    (p:ℂ)⁻¹ * (∑ j ∈ Finset.range p, f ((w+j)/p)) + d*f (p*w) = e*f w

theorem harmonic_translate_equation (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (hol : DifferentiableOn ℂ f {z | 0 < z.im}) (hz : ZeroAtFilter I∞ f)
    (p : ℕ) (hp : 0 < p) (d e : ℂ) (law : harmonicTranslateLaw f p d e)
    (m : ℕ) (hm : 0 < m) :
    harmonicAxisPositive f (p*m) + d * (if p ∣ m then harmonicAxisPositive f (m/p) else 0)
      = e * harmonicAxisPositive f m := by
  let a := harmonicTaylor f
  let b := harmonicInsertDegrees p a
  let c := harmonicInsertDegrees p b
  let u := harmonicTranslateAverage p a
  let v := fun n => u n + d*c n - e*b n
  have h0 : a 0 = 0 := by
    simp [a,harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos hz]
  have hv0 : v 0 = 0 := by
    simp [v,u,c,b,harmonicInsertDegrees,harmonicTranslateAverage,h0]
  have hs := harmonic_taylor_expansion f per hol hz
  have hv : v = 0 := by
    apply harmonic_translate_unique _ hv0
    intro z hz'
    have pos (x : ℂ) (hx : 0 < x.im) : 0 < ((p:ℂ)*x).im := by
      simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
      positivity
    have hpz := pos z hz'
    have sb := harmonic_dilate_sum p hp a z _ (hs _ hpz)
    have sc := harmonic_dilate_sum p hp b z _
      (harmonic_dilate_sum p hp a _ _ (hs _ (pos _ hpz)))
    have hu (j : ℕ) : HasSum
        (fun n => (a n * qParam 1 ((j:ℂ)/p)^n) * qParam 1 z ^ n)
        (f ((p*z+j)/p)) := by
      have hne : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [add_div, mul_div_cancel_left₀ _ hne]
      have hi : 0 < (z+(j:ℂ)/p).im := by simpa [Complex.div_im] using hz'
      convert hs _ hi using 1
      funext n
      have he : qParam 1 (z+(j:ℂ)/p) = qParam 1 ((j:ℂ)/p)*qParam 1 z := by
        unfold qParam
        rw [← exp_add]
        congr 1
        ring
      rw [he,mul_pow,← mul_assoc]
    have su := (hasSum_sum (s:=Finset.range p) (fun j _ => hu j)).mul_left (p:ℂ)⁻¹
    have ht := (su.add (sc.mul_left d)).sub (sb.mul_left e)
    rw [law _ hpz, sub_self] at ht
    convert ht using 1
    funext n
    simp only [v, u, harmonicTranslateAverage, sub_mul, add_mul, mul_assoc, Finset.sum_mul]
    rfl
  have h := sub_eq_zero.mp (show u (p*m) + d*c (p*m) - e*b (p*m) = 0 from congrFun hv (p*m))
  have hb (n : ℕ) : b (p*n) = a n := by
    simp [b,harmonicInsertDegrees,Nat.mul_div_cancel_left _ hp]
  have hc : c (p*m) = b m := by
    simp [c,harmonicInsertDegrees,Nat.mul_div_cancel_left _ hp]
  unfold u at h
  rw [hc,hb,harmonic_translate_multiple p hp a m] at h
  by_cases hd : p ∣ m
  · simpa only [b, harmonicInsertDegrees, if_pos hd, a, harmonic_taylor_positive f hm,
      harmonic_taylor_positive f (Nat.mul_pos hp hm),
      harmonic_taylor_positive f (Nat.div_pos (Nat.le_of_dvd hm hd) hp)] using h
  · simpa only [b,harmonicInsertDegrees,if_neg hd,a,harmonic_taylor_positive f hm,
      harmonic_taylor_positive f (Nat.mul_pos hp hm)] using h

theorem harmonic_translate_T (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (hol : DifferentiableOn ℂ f {z | 0 < z.im}) (hz : ZeroAtFilter I∞ f)
    (p : ℕ) (hp : 0 < p) (k : ℕ) (e : ℂ)
    (law : harmonicTranslateLaw f p ((p:ℂ)^k) e) :
    harmonicClassicalT k p (harmonicAxisPositive f) e := by
  intro m hm
  simpa only [mul_ite, mul_zero] using
    harmonic_translate_equation f per hol hz p hp _ _ law m hm

theorem harmonic_translate_U_zero (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (hol : DifferentiableOn ℂ f {z | 0 < z.im}) (hz : ZeroAtFilter I∞ f)
    (p : ℕ) (hp : 0 < p) (law : harmonicTranslateLaw f p 0 0)
    (m : ℕ) (hm : 0 < m) : harmonicAxisPositive f (p*m) = 0 := by
  simpa using harmonic_translate_equation f per hol hz p hp _ _ law m hm

end QuadraticTwists.Hilbert.Hecke
