import QuadraticTwists.MixedPartial
import QuadraticTwists.MixedReciprocal
import QuadraticTwists.MixedHarmonic

/-! # The analytic inputs for the mixed series from periodic Davenport cancellation

The reciprocal identity implies nonvanishing. Positivity then follows
from the nonnegative coefficients of the convolution with zeta.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedInput
open Real Finset Filter Topology MixedSeries MixedCharacter TraceError

/-- Control the harmonic convolution without any sign assumption on
the limiting signed mean. -/
theorem mean_error {γ C : ℝ} (hγ : HarmonicBound γ C)
    {m : ℕ → ℝ} (hm : ∀ n, |m n| ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
  |H m x - ((log x + γ) * summatory m x - logPrefix m x)| ≤ C := by
  have hp : 0 < x := by linarith
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hγ 1 le_rfl)
  rw [expand_H,summatory,logPrefix,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _a ∈ cut x, C/x) (sum_le_sum ?_) ?_
  · intro a ha
    have hpa := (bounds ha).1
    have hqa := (bounds ha).2
    rw [show m a / a * MixedSeries.harmonic (x/a) - ((log x + γ) * (m a / a) - m a / a * log a) =
        (m a / a)*(MixedSeries.harmonic (x/a)-(log (x/a)+γ)) by
          rw [Real.log_div hp.ne' hpa.ne']; ring, abs_mul,abs_div,abs_of_pos hpa]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (hm a) hpa.le)
        (hγ _ ((one_le_div hpa).mpr hqa)) (abs_nonneg _) (by positivity)) ?_
    exact le_of_eq (by field_simp)
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (count x hx) (by positivity : 0 ≤ C/x)).trans_eq
      (mul_div_cancel₀ _ hp.ne')

variable (R : Pair)

theorem positive_value {γ B : ℝ} (hγ : HarmonicBound γ B)
    {V C : ℝ} (hi : V * Lproduct R = 1)
    (hs : ∀ x : ℝ, |summatory (signed R) x| ≤ 2*C)
    (hr : ∀ x : ℝ, 1 ≤ x → |log x * (summatory (signed R) x - V)| ≤ 2*C)
    (hd : ∀ x : ℝ, |logPrefix (signed R) x| ≤ 4*C) : 0 < Lproduct R := by
  have hv : 0 ≤ V := by
    by_contra! hn
    let K := B + 6*C + |γ| * (2*C)
    obtain ⟨x,hx,hk⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (tendsto_log_atTop.eventually (eventually_gt_atTop (K / -V)))).exists
    have hh : 0 ≤ H (signed R) x :=
      sum_nonneg fun i _ => div_nonneg (coeff_nonneg R i) (Nat.cast_nonneg _)
    have he := mean_error hγ (signed_bound R) hx
    have hg : |γ * summatory (signed R) x| ≤ |γ| * (2*C) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs x) (abs_nonneg _)
    have hk' : K < log x * -V := (div_lt_iff₀ (by linarith : 0 < -V)).mp hk
    unfold K at hk'
    linarith only [hh,abs_le.mp he,abs_le.mp hg,abs_le.mp (hr x hx),abs_le.mp (hd x),hk']
  by_contra! hl
  linarith [mul_nonpos_of_nonneg_of_nonpos hv hl]

/-- All signed bounds use one common constant. The only unproved
analytic hypothesis is periodic Davenport cancellation. -/
theorem input (d : Davenport) :
    ∃ γ C : ℝ, MixedSeries.Input (signed R) (MixedDiagonal.ψ R) (Lproduct R) C ∧
      HarmonicBound γ C := by
  obtain ⟨C,hC,h⟩ := d (MixedTrace.Q R) (MixedTrace.Q_pos R) (MixedDiagonal.ψ R)
    (periodic R) (point_bound R)
  have hm : Cancellation (signed R) C := h
  obtain ⟨V,hv,hs,hr,hd⟩ := signed_estimates hC hm
  have hi := inverse_limit R hv
  have hl := positive_value R harmonic_euler hi hs hr hd
  have he : V = 1/Lproduct R := (eq_div_iff hl.ne').mpr hi
  rw [he] at hr
  let K := max (period R) (4*C)
  have hp : period R ≤ K := le_max_left _ _
  have hc : 4*C ≤ K := le_max_right _ _
  have hk : 2*C ≤ K := by linarith
  have hd' := MixedCharacter.input R hp hl (fun x _ => (hs x).trans hk)
    (fun x hx => (hr x hx).trans hk) (fun x _ => (hd x).trans hc)
  refine ⟨eulerMascheroniConstant,K,hd',fun x hx => ?_⟩
  exact (harmonic_euler x hx).trans (div_le_div_of_nonneg_right hd'.const (by linarith))

end QuadraticTwists.Arithmetic.MixedInput
