import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A29. Elementary estimates for the logarithmic integral with lower endpoint two. -/

namespace Manin

open Filter MeasureTheory Real Set

noncomputable def unitaryLi (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

private theorem li_deriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt unitaryLi (log x)⁻¹ x := by
  have hc (t : ℝ) (ht : 2 ≤ t) : ContinuousAt (fun y => (log y)⁻¹) t :=
    (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos (by linarith)).ne'
  refine intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hx fun t ht => (hc t ht.1).continuousWithinAt)
    ?_ (hc x hx)
  exact Real.measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter

private noncomputable def liError (x : ℝ) : ℝ := unitaryLi x - x / log x
private noncomputable def liScale (x : ℝ) : ℝ := x / (log x) ^ 2

private theorem error_deriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt liError (1 / (log x) ^ 2) x := by
  have hx' : x ≠ 0 := by linarith
  have h : log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  refine ((li_deriv hx).sub ((hasDerivAt_id' x).div (Real.hasDerivAt_log hx') h)).congr_deriv ?_
  field_simp
  ring

private theorem majorant_deriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun y => 2 * liScale y - liError y) ((log x - 4) / (log x) ^ 3) x := by
  have hx' : x ≠ 0 := by linarith
  have h : log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hd := (hasDerivAt_id' x).div ((Real.hasDerivAt_log hx').pow 2) (pow_ne_zero 2 h)
  refine ((hd.const_mul 2).sub (error_deriv hx)).congr_deriv ?_
  norm_num
  field_simp
  ring

private theorem li_mono {f f' : ℝ → ℝ} (hd : ∀ {x}, 2 ≤ x → HasDerivAt f (f' x) x)
    (hp : ∀ x, 4 ≤ log x → 0 ≤ f' x) : MonotoneOn f (Ici (exp 4)) := by
  have ha : 2 ≤ exp 4 := by linarith [Real.add_one_le_exp 4]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f' := f')
    (fun _ hx => (hd (ha.trans hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (hd (ha.trans (interior_subset hx))).hasDerivWithinAt) ?_
  intro x hx
  apply hp
  simpa only [Real.log_exp] using Real.log_le_log (exp_pos 4) (show exp 4 ≤ x from interior_subset hx)

/-- On the tail, both the error and twice its scale minus the error are increasing. -/
theorem unitary_li_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |unitaryLi x - x / Real.log x| ≤ C * (x / (Real.log x) ^ 2) := by
  have h₁ : MonotoneOn liError (Ici (exp 4)) :=
    li_mono (f' := fun x => 1 / (log x) ^ 2) error_deriv (fun _ _ => by positivity)
  have h₂ : MonotoneOn (fun y => 2 * liScale y - liError y) (Ici (exp 4)) := by
    apply li_mono (f' := fun x => (log x - 4) / (log x) ^ 3) majorant_deriv
    intro x hx
    exact div_nonneg (sub_nonneg.mpr hx) (pow_nonneg (by linarith) _)
  let a := exp 4
  have ha : 0 < liScale a := by
    unfold liScale a
    rw [Real.log_exp]
    positivity
  refine ⟨2 + |liError a| / liScale a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  have h₃ : liError a ≤ liError x := h₁ (le_refl a) hx hx
  have h₄ : 2 * liScale a - liError a ≤ 2 * liScale x - liError x := h₂ (le_refl a) hx hx
  have h₅ : liScale a ≤ liScale x := by linarith
  have h₆ : |liError a| ≤ |liError a| / liScale a * liScale x := by
    calc
      _ = |liError a| / liScale a * liScale a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)
  change |liError x| ≤ (2 + |liError a| / liScale a) * liScale x
  rw [add_mul, abs_le]
  constructor <;> linarith [le_abs_self (liError a), neg_le_abs (liError a)]

theorem unitary_li_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |unitaryLi x| ≤ C * x := by
  obtain ⟨C, hC, h⟩ := unitary_li_bound
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (exp 1)] with x hx h₁
  have hp : 0 < x := (exp_pos _).trans_le h₁
  have hl : 1 ≤ log x := by simpa only [log_exp] using log_le_log (exp_pos _) h₁
  have h₂ : x / (log x) ^ 2 ≤ x := div_le_self hp.le (one_le_pow₀ hl)
  have h₃ : x / log x ≤ x := div_le_self hp.le hl
  calc
    |unitaryLi x| ≤ |unitaryLi x - x / log x| + |x / log x| := by
      simpa only [sub_add_cancel] using abs_add_le (unitaryLi x - x / log x) (x / log x)
    _ ≤ C * x + x := add_le_add (hx.trans (mul_le_mul_of_nonneg_left h₂ hC.le))
      ((abs_of_nonneg (div_nonneg hp.le (zero_le_one.trans hl))).le.trans h₃)
    _ = _ := by ring

end Manin
