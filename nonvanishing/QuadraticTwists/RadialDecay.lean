import QuadraticTwists.Amplitude
import QuadraticTwists.LogCoordinates

/-! # Radial nonstationarity up to and including the transition
In logarithmic coordinates simultaneous translation of both variables
rescales the part of the phase depending on the window. Every positive
order derivative in that direction therefore equals the first. -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Arithmetic
open Arithmetic.Sieve (K)
open DoublePoisson.Dyadic (scale scale_pos)

def radialDirection : ℝ × ℝ := (1,1)

def RadialTest (W : ℝ × ℝ → ℂ) (D : ℕ → ℝ) : Prop :=
  Continuous W ∧ (∀ p, W p ≠ 0 → band p) ∧
  ∃ g : ℕ → ℝ × ℝ → ℂ, g 0 = W ∧
    (∀ n p, HasDerivAt (fun s => g n (slice p radialDirection s)) (g (n+1) p) 0) ∧
    ∀ n p, ‖g n p‖ ≤ D n

/-- General repeated integration by parts along a fixed direction.
The estimate for R below one is included by the trivial integral bound. -/
def RadialIBP : Prop :=
  ∀ (D : ℕ → ℝ) (s : ℝ), 0 < s → ∃ L : ℝ, 0 < L ∧
    ∀ W, RadialTest W D → ∀ g, Jet radialDirection g → Continuous (g 0) →
    ∀ R : ℝ, 0 < R →
    (∀ p, band p → R ≤ |g 1 p| ∧ ∀ n, |g (n+1) p| ≤ |g 1 p|) →
    ‖oscillate W (g 0)‖ ≤ L * R^(-s)

theorem radial_amplitudes (H : MellinBounds.Inputs) :
    ∃ D : ℕ → ℝ, ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ b, RadialTest (window J L u b) D := by
  obtain ⟨C,hc⟩ := Amplitude.cutoff_bounds
  let D := Amplitude.combine C Amplitude.amount
  refine ⟨Amplitude.combine D D,?_⟩
  intro J L hk he u hu b
  refine ⟨window_continuous J L hu b,window_band J L u b,
    fun n p => (Amplitude.product J L u b radialDirection n p : ℂ),
    funext (Amplitude.product_zero J L hu b radialDirection),?_,?_⟩
  · intro n p
    exact (Amplitude.product_diff J L hu b radialDirection n p).ofReal_comp
  · intro n p
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact Amplitude.multiplied
      (Amplitude.profile_coeff H J hk (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1))
        (X := Prod.fst) (d := radialDirection) (by norm_num [radialDirection]) hc)
      (Amplitude.profile_coeff H L (hk.trans_eq he) (scale_pos b.2)
        (X := Prod.snd) (d := radialDirection) (by norm_num [radialDirection]) hc) n p

theorem radial_center {p : ℝ × ℝ} (hp : band p) : 1/2 ≤ exp (center p) := by
  have h : min p.1 p.2 ≤ center p := by
    unfold center
    linarith [min_le_left p.1 p.2,min_le_right p.1 p.2]
  exact le_trans (by rw [min_def]; split; exact hp.1; exact hp.2.2.1) (Real.exp_le_exp.mpr h)

variable {C A B k : ℝ}

theorem radial_amgm (hab : C^2 ≤ 4*A*B) (p : ℝ × ℝ) :
    C * exp (center p) ≤ |A * exp p.1 + B * exp p.2| := by
  have h : exp (center p)^2 = exp p.1 * exp p.2 := by
    rw [sq,← Real.exp_add,← Real.exp_add,show center p + center p = p.1 + p.2 by unfold center; ring]
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [mul_pow,h,sq_abs]
  nlinarith only [sq_nonneg (A * exp p.1 - B * exp p.2),
    mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ exp p.1 * exp p.2)]

theorem radial_tangent (hc : 0 < C) (hab : C^2 ≤ 4*A*B) (t : ℝ)
    {p : ℝ × ℝ} (hp : band p) :
    (C*cos t)^2 ≤ 4*C * |terms C A B t radialDirection p 1| := by
  have h₁ := radial_amgm hab p
  have h₂ := abs_sub_abs_le_abs_sub (A * exp p.1 + B * exp p.2) (C*sin t * exp (center p))
  rw [abs_sub_comm,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos (Real.exp_pos _)] at h₂
  have h₃ : (cos t)^2 ≤ 2 * (1 - |sin t|) := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (1-|sin t|),sq_abs (sin t)]
  have h₄ : C * (1 - |sin t|) * (1/2) ≤ |terms C A B t radialDirection p 1| := by
    refine (mul_le_mul_of_nonneg_left (radial_center hp)
      (mul_nonneg hc.le (sub_nonneg.mpr (Real.abs_sin_le_one t)))).trans ?_
    rw [terms,show center radialDirection = 1 by norm_num [center,radialDirection]]
    simp only [radialDirection,pow_one,one_mul,mul_one,sub_sub]
    linarith only [h₁,h₂]
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg C),
    mul_le_mul_of_nonneg_left h₄ hc.le]

theorem radial_bound {t : ℝ} (hk : 0 < k) (hc : 0 < C)
    (hh : C ≤ 4*π*k^(3/2:ℝ)) (hab : C^2 ≤ 4*A*B) (ht : k/16 ≤ |C*cos t|)
    {p : ℝ × ℝ} (hp : band p) :
    k^(1/2:ℝ)/(4096*π) ≤ |terms C A B t radialDirection p 1| := by
  have h := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_abs] at h
  have hg := h.trans (radial_tangent hc hab t hp)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < k^(3/2:ℝ))
  rw [← Real.rpow_add hk,show (1/2:ℝ)+3/2 = 2 by norm_num,Real.rpow_two]
  linarith only [hg,mul_le_mul_of_nonneg_right hh
    (abs_nonneg (terms C A B t radialDirection p 1))]

/-- Uniform radial decay on the side C² ≤ 4AB. The inequality is
nonstrict, in particular the transition incurs no loss. -/
theorem radial_decay (I : RadialIBP) (H : MellinBounds.Inputs) {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ (b : ℤ × ℤ) (C A B t ν : ℝ),
      0 < C → C ≤ 4*π*K J^(3/2:ℝ) → C^2 ≤ 4*A*B → K J/16 ≤ |C*cos t| →
      ‖oscillate (window J L u b) (phase C A B t ν)‖ ≤ D*K J^(-s) := by
  obtain ⟨D,hD⟩ := radial_amplitudes H
  obtain ⟨P,hP,h⟩ := I D (2*s) (by positivity)
  refine ⟨P*(4096*π)^(2*s),by positivity,?_⟩
  intro J L hk he u hu b C A B t ν hc hh hab ht
  have hj : 0 < K J := by linarith
  have hg : Continuous (phase C A B t ν) := by unfold phase center; fun_prop
  have hz (p : ℝ × ℝ) (n : ℕ) : jets C A B t ν radialDirection (n+1) p =
      jets C A B t ν radialDirection 1 p := by
    simp [jets,terms,show center radialDirection = 1 by norm_num [center,radialDirection],
      show radialDirection.1 = 1 from rfl,show radialDirection.2 = 1 from rfl]
  refine (h _ (hD J L hk he u hu b) _ (jet_phase C A B t ν radialDirection) hg
    (K J^(1/2:ℝ)/(4096*π)) (by positivity)
    (fun p hp => ⟨radial_bound hj hc hh hab ht hp,fun n => (congrArg abs (hz p n)).le⟩)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hj.le,
    show (1/2:ℝ)*-(2*s) = -s by ring, Real.rpow_neg (by positivity : 0 ≤ 4096*π),
    div_inv_eq_mul]
  ring

end QuadraticTwists.Frequency
