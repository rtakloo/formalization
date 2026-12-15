import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The elementary oscillator estimate used in Lemma 4.1

The normalized energy w² + w'²/Q has its maximum at π/2.
Cauchy's mean value theorem with the cotangent gives the first
Volterra correction without integration at a singular endpoint.
-/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Real Set

def potential (κ t : ℝ) := κ^2 + 1/(4*(sin t)^2)

structure Oscillator (κ A : ℝ) (w v : ℝ → ℝ) : Prop where
  dw : ∀ x ∈ Ioo 0 π, HasDerivAt w (v x) x
  dv : ∀ x ∈ Ioo 0 π, HasDerivAt v (-potential κ x * w x) x
  center : w (π/2) = A
  rest : v (π/2) = 0

def energy (κ : ℝ) (w v : ℝ → ℝ) (x : ℝ) := w x ^ 2 + (v x)^2 / potential κ x

variable {κ A : ℝ} {w v : ℝ → ℝ}

theorem pot_pos {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < potential κ x := by
  have hs := Real.sin_pos_of_mem_Ioo hx
  unfold potential
  positivity

theorem d_pot {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (potential κ) (-cos x / (2*sin x ^ 3)) x := by
  have hs := sin_pos_of_mem_Ioo hx
  have he := (((hasDerivAt_const x (1:ℝ)).div
    (((Real.hasDerivAt_sin x).pow 2).const_mul 4) (by positivity)).const_add (κ^2))
  convert he using 1
  field_simp
  ring

theorem d_energy (o : Oscillator κ A w v) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (energy κ w v)
      ((v x)^2 * cos x / (2*sin x ^ 3 * potential κ x ^ 2)) x := by
  have hs := sin_pos_of_mem_Ioo hx
  have hq := pot_pos (κ := κ) hx
  have he := ((o.dw x hx).pow 2).add (((o.dv x hx).pow 2).div (d_pot hx) hq.ne')
  convert he using 1
  field_simp
  ring

theorem midpoint : π/2 ∈ Ioo 0 π := by constructor <;> linarith [pi_pos]

theorem energy_le (o : Oscillator κ A w v) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    energy κ w v x ≤ A^2 := by
  have hc : energy κ w v (π/2) = A^2 := by simp [energy,o.center,o.rest]
  rw [← hc]
  rcases lt_trichotomy x (π/2) with h|h|h
  · have hs : Icc x (π/2) ⊆ Ioo 0 π := fun _ hy =>
      ⟨hx.1.trans_le hy.1,hy.2.trans_lt midpoint.2⟩
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (energy κ w v)
      (fun t => (v t)^2 * cos t / (2*sin t ^ 3 * potential κ t ^ 2)) h
      (fun _ hy => (d_energy o (hs hy)).continuousAt.continuousWithinAt)
      (fun _ hy => d_energy o (hs (Ioo_subset_Icc_self hy)))
    have ht' := hs (Ioo_subset_Icc_self ht)
    have hp := sin_pos_of_mem_Ioo ht'
    have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.mpr midpoint.1.le).trans ht'.1.le) ht.2.le
    apply sub_nonneg.mp
    have hn : 0 ≤ (v t)^2 * cos t / (2*sin t ^ 3 * potential κ t ^ 2) := by positivity
    rw [he,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hn
    exact hn
  · rw [h]
  · have hs : Icc (π/2) x ⊆ Ioo 0 π := fun _ hy =>
      ⟨midpoint.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (energy κ w v)
      (fun t => (v t)^2 * cos t / (2*sin t ^ 3 * potential κ t ^ 2)) h
      (fun _ hy => (d_energy o (hs hy)).continuousAt.continuousWithinAt)
      (fun _ hy => d_energy o (hs (Ioo_subset_Icc_self hy)))
    have ht' := hs (Ioo_subset_Icc_self ht)
    have hp := sin_pos_of_mem_Ioo ht'
    have hcos := cos_nonpos_of_pi_div_two_le_of_le ht.1.le
      (ht'.2.le.trans (le_add_of_nonneg_right midpoint.1.le))
    apply sub_nonpos.mp
    suffices hn : (v t)^2 * cos t / (2*sin t ^ 3 * potential κ t ^ 2) ≤ 0 by
      rw [he,div_le_iff₀ (sub_pos.mpr h),zero_mul] at hn
      exact hn
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hcos)
      (by positivity)

theorem amp_bound (o : Oscillator κ A w v) {x : ℝ} (hx : x ∈ Ioo 0 π) : |w x| ≤ |A| := by
  have hq := pot_pos (κ := κ) hx
  have he : (w x)^2 ≤ A^2 :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hq.le)).trans (energy_le o hx)
  exact sq_le_sq.mp he

def cotangent (x : ℝ) := cos x / sin x

theorem d_cot {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt cotangent (-1/(sin x)^2) x := by
  convert (hasDerivAt_cos x).div (hasDerivAt_sin x) (sin_pos_of_mem_Ioo hx).ne' using 1
  congr 1
  nlinarith [sin_sq_add_cos_sq x]

def wave (κ t : ℝ) (w v : ℝ → ℝ) (x : ℝ) :=
  w x * cos (κ*(t-x)) + v x * sin (κ*(t-x)) / κ

theorem d_wave (o : Oscillator κ A w v) (hk : 0 < κ) (t : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (wave κ t w v) ((w x * sin (κ*(t-x))/(4*κ)) * (-1/(sin x)^2)) x := by
  have hs := sin_pos_of_mem_Ioo hx
  have ha := ((hasDerivAt_id' x).const_sub t).const_mul κ
  have he := ((o.dw x hx).mul ha.cos).add (((o.dv x hx).mul ha.sin).div_const κ)
  convert he using 1
  unfold potential
  field_simp
  ring

theorem wave_bound (o : Oscillator κ A w v) (hk : 0 < κ) (t : ℝ) {a b : ℝ}
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) (hab : a < b) :
    |wave κ t w v b-wave κ t w v a| ≤ |cotangent b - cotangent a| * (|A|/(4*κ)) := by
  have hs : Icc a b ⊆ Ioo 0 π := fun _ hy => ⟨ha.1.trans_le hy.1,hy.2.trans_lt hb.2⟩
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (wave κ t w v)
    (fun x => (w x * sin (κ*(t-x))/(4*κ)) * (-1/(sin x)^2)) hab
    (fun _ hy => (d_wave o hk t (hs hy)).continuousAt.continuousWithinAt)
    (fun _ hy => d_wave o hk t (hs (Ioo_subset_Icc_self hy)))
    cotangent (fun x => -1/(sin x)^2)
    (fun _ hy => (d_cot (hs hy)).continuousAt.continuousWithinAt)
    (fun _ hy => d_cot (hs (Ioo_subset_Icc_self hy)))
  have h := hs (Ioo_subset_Icc_self hx)
  have hp := sin_pos_of_mem_Ioo h
  have ee : wave κ t w v b - wave κ t w v a =
      (cotangent b - cotangent a) * (w x * sin (κ*(t-x))/(4*κ)) := by
    apply mul_right_cancel₀ (show (-1:ℝ)/(sin x)^2 ≠ 0 by positivity)
    rw [← he]
    ring
  rw [ee,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_div,abs_mul,abs_of_pos (show 0 < 4*κ by positivity)]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
    (amp_bound o h)) (by positivity)

theorem wave_error (o : Oscillator κ A w v) (hk : 0 < κ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    |w t - A * cos (κ*(t-π/2))| ≤ |A|/(4*κ*sin t) := by
  have hs := sin_pos_of_mem_Ioo ht
  have he : |wave κ t w v t - wave κ t w v (π/2)| ≤
      |cotangent t - cotangent (π/2)| * (|A|/(4*κ)) := by
    rcases lt_trichotomy t (π/2) with h|h|h
    · rw [abs_sub_comm,abs_sub_comm (cotangent t)]
      exact wave_bound o hk t ht midpoint h
    · simp [h]
    · exact wave_bound o hk t midpoint ht h
  simp only [wave,sub_self,mul_zero,cos_zero,mul_one,sin_zero,zero_div,add_zero,
    o.center,o.rest,zero_mul,cotangent,cos_pi_div_two,sub_zero] at he
  apply he.trans
  rw [abs_div,abs_of_pos hs]
  have hc := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_cos_le_one t) hs.le)
    (show 0 ≤ |A|/(4*κ) by positivity)
  exact hc.trans_eq (by ring)

end QuadraticTwists.ClassicalFour
