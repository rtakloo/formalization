import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-! §6. The additive character of ℚₚ with positive exponential on ℤ[1/p]
and kernel ℤₚ. -/

namespace Manin

open Filter Topology

def PadicFraction (p : ℕ) (q : ℚ) : Prop :=
  ∃ (n : ℕ) (a : ℤ), (p : ℚ) ^ n * q = (a : ℚ)

variable {p : ℕ} {q r : ℚ}

theorem padicFraction_add (hq : PadicFraction p q) (hr : PadicFraction p r) :
    PadicFraction p (q + r) := by
  obtain ⟨n, a, ha⟩ := hq
  obtain ⟨m, b, hb⟩ := hr
  refine ⟨n + m, (p : ℤ) ^ m * a + (p : ℤ) ^ n * b, ?_⟩
  push_cast
  rw [← ha, ← hb, pow_add]
  ring

theorem padicFraction_neg (hq : PadicFraction p q) : PadicFraction p (-q) := by
  obtain ⟨n, a, ha⟩ := hq
  exact ⟨n, -a, by rw [mul_neg, ha, Int.cast_neg]⟩

variable [hp : Fact p.Prime]

theorem padicFraction_div (a : ℤ) (n : ℕ) : PadicFraction p ((a : ℚ) / (p : ℚ) ^ n) :=
  ⟨n, a, mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))⟩

theorem exists_padic_fraction (x : ℚ_[p]) :
    ∃ q : ℚ, PadicFraction p q ∧ ‖x - (q : ℚ_[p])‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, ⟨0, 0, by simp⟩, by simp [hx]⟩
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (inv_pos.mpr (norm_pos_iff.mpr hx))
  have hpn : 0 < ‖(p : ℚ_[p]) ^ n‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hi : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
    rw [norm_mul, padicNormE.norm_p_pow]
    rw [← one_div, lt_div_iff₀ (norm_pos_iff.mpr hx)] at hn
    exact hn.le
  let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * x, hi⟩
  let a := z.appr n
  have hh : ‖(p : ℚ_[p]) ^ n * x - (a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (PadicInt.appr_spec n z)
  refine ⟨((a : ℤ) : ℚ) / (p : ℚ) ^ n, padicFraction_div _ _, ?_⟩
  push_cast
  apply le_of_mul_le_mul_left _ hpn
  rw [← norm_mul, mul_sub, mul_div_cancel₀ _ (norm_pos_iff.mp hpn),
    mul_one, padicNormE.norm_p_pow]
  exact hh

theorem padicFraction_integral (hq : PadicFraction p q) (h : ‖(q : ℚ_[p])‖ ≤ 1) :
    ∃ a : ℤ, q = (a : ℚ) := by
  obtain ⟨n, a, ha⟩ := hq
  have he : (p : ℚ_[p]) ^ n * (q : ℚ_[p]) = (a : ℚ_[p]) := by exact_mod_cast ha
  have hn : ‖(a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_intCast_eq_padic_norm, ← he, norm_mul, padicNormE.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) h
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  obtain ⟨b, rfl⟩ := hn
  refine ⟨b, mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ) ≠ 0)) ?_⟩
  rw [ha]
  push_cast
  rfl

theorem padic_fraction_exp_eq {x : ℚ_[p]} (hq : PadicFraction p q) (hr : PadicFraction p r)
    (hqx : ‖x - (q : ℚ_[p])‖ ≤ 1) (hrx : ‖x - (r : ℚ_[p])‖ ≤ 1) :
    Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) =
      Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I)) := by
  have hd : ‖((q - r : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [Rat.cast_sub, show (q : ℚ_[p]) - r = (x - r) + -(x - q) by ring]
    exact (padicNormE.nonarchimedean _ _).trans (max_le hrx (by rw [norm_neg]; exact hqx))
  have hqr : PadicFraction p (q - r) := by
    rw [sub_eq_add_neg]
    exact padicFraction_add hq (padicFraction_neg hr)
  obtain ⟨a, ha⟩ := padicFraction_integral hqr hd
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, ← sub_mul, ← Rat.cast_sub, ha, Rat.cast_intCast,
    Complex.exp_eq_one_iff]
  exact ⟨a, rfl⟩

theorem exists_standard_padic_character (p : ℕ) [Fact p.Prime] :
    ∃ θ : AddChar ℚ_[p] ℂ, (∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) ∧
      (∀ (a : ℤ) (n : ℕ), θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
        Complex.exp (((a : ℂ) / (p : ℂ) ^ n) * (2 * Real.pi * Complex.I))) ∧
      (∀ x, ‖θ x‖ = 1) ∧ Continuous θ := by
  choose q hq hx using (exists_padic_fraction (p := p))
  let f := fun x => Complex.exp ((q x : ℂ) * (2 * Real.pi * Complex.I))
  have he (x : ℚ_[p]) (r : ℚ) (hr : PadicFraction p r) (hd : ‖x - (r : ℚ_[p])‖ ≤ 1) :
      f x = Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I)) :=
    padic_fraction_exp_eq (hq x) hr (hx x) hd
  have hker (x : ℚ_[p]) : f x = 1 ↔ ‖x‖ ≤ 1 := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp h
      have hq' : q x = (a : ℚ) := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero ha
      have hq'' : ‖(q x : ℚ_[p])‖ ≤ 1 := by
        rw [hq', Rat.cast_intCast]
        exact PadicInt.norm_le_one (a : ℤ_[p])
      simpa only [sub_add_cancel] using
        (padicNormE.nonarchimedean _ _).trans (max_le (hx x) hq'')
    · intro h
      rw [he x 0 ⟨0, 0, by simp⟩ (by simpa using h)]
      simp
  have hadd (x y : ℚ_[p]) : f (x + y) = f x * f y := by
    have hd : ‖x + y - ((q x + q y : ℚ) : ℚ_[p])‖ ≤ 1 := by
      rw [Rat.cast_add, add_sub_add_comm]
      exact (padicNormE.nonarchimedean _ _).trans (max_le (hx x) (hx y))
    rw [he _ _ (padicFraction_add (hq x) (hq y)) hd, Rat.cast_add, add_mul, Complex.exp_add]
  let θ : AddChar ℚ_[p] ℂ :=
    ⟨f, (hker 0).mpr (by simp), hadd⟩
  refine ⟨θ, hker, ?_, ?_, ?_⟩
  · intro a n
    change f _ = _
    rw [he _ _ (padicFraction_div a n) (by push_cast; simp)]
    push_cast
    rfl
  · intro x
    change ‖f x‖ = 1
    unfold f
    rw [← mul_assoc, ← Complex.ofReal_ratCast, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  · change Continuous f
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.congr (f := fun _ => f x) continuousAt_const
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    have hdist : ‖y - x‖ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le
    simpa only [sub_add_cancel, (hker _).mpr hdist, one_mul] using (hadd (y - x) x).symm

end Manin
