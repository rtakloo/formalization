import QuadraticTwists.Frequency
import QuadraticTwists.MixedCharacter

/-! # Balancing unequal conductor scales and controlling the §20.1 diagonal -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real
open Arithmetic.Petersson (B)

structure TwoScales (k q r v M N c η ξ : ℝ) : Prop where
  hk : 1 ≤ k
  hq : 1 ≤ q
  hr : 1 ≤ r
  hv : 0 < v
  hm : 0 < M
  hn : 0 < N
  hc : 1 ≤ c
  gap : 2*ξ < η
  conductor : q*r*v ≤ k^(1-η)
  upper₁ : M ≤ k*q*k^ξ
  upper₂ : N ≤ k*r*k^ξ
  keep : c*k ≤ 4*B*√(v*M*N)

variable {k q r v M N c η ξ : ℝ} (h : TwoScales k q r v M N c η ξ)
include h

/-- The geometric mean conductor preserves the two frequency spacings
and the area. No estimate comparing the two conductors enters. -/
theorem balanced :
    ∃ X Y : ℝ, Scales k (√(q*r)) v X Y c η ξ ∧ X*Y = M*N ∧
      angular v X Y c = angular v M N c ∧ step X c (√(q*r)) = step M c q ∧
      step Y c (√(q*r)) = step N c r := by
  have hq := one_pos.trans_le h.hq
  have hr := one_pos.trans_le h.hr
  have hc := one_pos.trans_le h.hc
  have hm := h.hm
  have hn := h.hn
  let z := √(q*r)
  have hz : 0 < z := by unfold z; positivity
  have hs : z^2 = q*r := Real.sq_sqrt (by positivity)
  have hp : M*(z/q)*(N*(z/r)) = M*N := by field_simp; rw [← hs]; ring
  refine ⟨M*(z/q),N*(z/r),?_,hp,?_,?_,?_⟩
  · refine ⟨h.hk,one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h.hq h.hr),h.hv,
      by positivity,by positivity,h.hc,h.gap,?_,?_,?_,?_⟩
    · simpa only [Real.sq_sqrt (by positivity : 0 ≤ q*r)] using h.conductor
    · exact (mul_le_mul_of_nonneg_right h.upper₁ (by positivity : 0 ≤ z/q)).trans_eq
        (by change _ = k*z*k^ξ; field_simp; ring)
    · exact (mul_le_mul_of_nonneg_right h.upper₂ (by positivity : 0 ≤ z/r)).trans_eq
        (by change _ = k*z*k^ξ; field_simp; ring)
    · rw [mul_assoc v,hp,← mul_assoc]; exact h.keep
  · unfold angular; rw [mul_assoc v,hp,← mul_assoc]
  · change step _ c z = _
    unfold step; field_simp; ring
  · change step _ c z = _
    unfold step; field_simp; ring

theorem two_spacing :
    k^(η-ξ) ≤ cost * step M c q ∧ k^(η-ξ) ≤ cost * step N c r ∧
    angular v M N c ≤ 4*π*(k^(1+ξ)*√(q*r*v)) := by
  obtain ⟨X,Y,hh,_,he,hx,hy⟩ := balanced h
  rw [← hx,← hy,← he]
  have hp := one_pos.trans_le h.hq
  have hr := one_pos.trans_le h.hr
  exact ⟨step_bound hh,step_bound (swap hh),
    by simpa only [sq_sqrt (by positivity : 0 ≤ q*r)] using (angle_bounds hh).2.1⟩

end QuadraticTwists.Frequency

namespace QuadraticTwists.Arithmetic.MixedDiagonal
open Real Sieve TraceError

theorem product_diagonal (H : MellinBounds.Inputs) (hd : Cost.DivisorBound) {ε : ℝ}
    (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pair, 8 ≤ K (left P) → ∀ r : ℕ, 0 < r →
      (P.D₁.q:ℝ)*P.D₂.q*r ≤ K (left P) →
      |MixedTrace.error P r| ≤ C * K (left P)^(-1/2+ε) * √((P.D₁.q:ℝ)*P.D₂.q*r) := by
  obtain ⟨A,hA,ha⟩ := pointwise H
  obtain ⟨D,hD,h⟩ := hd ε he
  refine ⟨A*D,by positivity,?_⟩
  intro P hk r hr hq
  let w := K (left P)
  let z := (P.D₁.q:ℝ)*P.D₂.q
  have hw : 0 < w := one_pos.trans (weight_gt _)
  have h₁ : (1:ℝ) ≤ P.D₁.q := by exact_mod_cast P.D₁.positive
  have h₂ : (1:ℝ) ≤ P.D₂.q := by exact_mod_cast P.D₂.positive
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le h₁ h₂
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrw := (le_mul_of_one_le_left (Nat.cast_nonneg r) hz).trans hq
  have hzw := (le_mul_of_one_le_right (zero_le_one.trans hz) hr').trans hq
  have hl : period P ≤ z := by
    unfold period z
    have hb := Nat.le_of_dvd (Nat.mul_pos P.D₁.positive P.D₂.positive) (Nat.lcm_dvd (dvd_mul_right P.D₁.q P.D₂.q) (dvd_mul_left P.D₂.q P.D₁.q))
    exact_mod_cast hb
  have hb : 0 ≤ period P := by unfold period; positivity
  have hτ := (h r hr).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hrw he.le) hD.le)
  have ht := ha P hk _ hb (MixedCharacter.prefix_bound P) r hr
  have hu := ht.trans (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hl hA.le) hτ
      (by unfold tau; positivity) (mul_nonneg hA.le (zero_le_one.trans hz))) hw.le)
  have hz0 := one_pos.trans_le hz
  refine ((div_le_iff₀ (by positivity : 0 < √(r:ℝ))).mp hu).trans ?_
  change A*z*(D*w^ε)/w * √(r:ℝ) ≤ A*D*w^(-1/2+ε)*√(z*r)
  rw [rpow_add hw,neg_div,rpow_neg hw.le,← sqrt_eq_rpow,sqrt_mul hz0.le]
  have hsq : z ≤ √z * √w := by
    simpa only [mul_self_sqrt hz0.le] using
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt hzw) (sqrt_nonneg z)
  field_simp
  rw [div_le_div_iff₀ hw (sqrt_pos.mpr hw)]
  have hmul := mul_le_mul_of_nonneg_right hsq (sqrt_nonneg w)
  rw [mul_assoc (√z),Real.mul_self_sqrt hw.le] at hmul
  linarith only [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ A*D*w^ε*√(r:ℝ))]

end QuadraticTwists.Arithmetic.MixedDiagonal
