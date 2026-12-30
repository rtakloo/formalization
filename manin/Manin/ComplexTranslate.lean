import Manin.BallPoints
import Manin.Untwist
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finiteness and reconstruction of the translated test in §4. -/

namespace Manin

open MeasureTheory Complex

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D : CountingData P A V} {κ : V →L[ℝ] ℝ}

/-- All points contributing to a translated compact test lie in a finite window. -/
theorem exists_translate_window (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    {g : V → ℂ} (hc : HasCompactSupport g) (t : V) :
    ∃ s : Finset P, ∀ x ∉ s, g (D.multiheight x - t) = 0 := by
  obtain ⟨r, hr⟩ := (show IsCompact (tsupport g) from hc).exists_bound_of_continuousOn
    continuous_id.continuousOn
  obtain ⟨s, hs⟩ := exists_ball_points hh t r
  refine ⟨s, fun x hx => ?_⟩
  by_contra hz
  exact hx ((hs x).mpr (hr _ (subset_closure hz)))

theorem summable_formula4 (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (φ : A → ℂ) {g : V → ℂ} (hc : HasCompactSupport g) (t : V) :
    Summable (fun x => φ (D.adelic x) * g (D.multiheight x - t)) := by
  obtain ⟨s, hs⟩ := exists_translate_window hh hc t
  exact (hasSum_sum_of_ne_finset_zero (s := s) (fun x hx => by simp [hs x hx])).summable

theorem tsum_complexWeight_parts (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (φ : A → ℂ) {g : V → ℂ} (hc : HasCompactSupport g) (t : V) :
    (∑' x, complexWeight D φ g t x) =
      (∑' x, translatedWeight D φ (fun w => (g w).re) t x) +
      (∑' x, translatedWeight D φ (fun w => (g w).im) t x) * I := by
  obtain ⟨s, hs⟩ := exists_translate_window hh hc t
  have h0 : ∀ x ∉ s, complexWeight D φ g t x = 0 :=
    fun x hx => by simp [complexWeight, hs x hx]
  have h1 : ∀ x ∉ s, translatedWeight D φ (fun w => (g w).re) t x = 0 :=
    fun x hx => by simp [translatedWeight, hs x hx]
  have h2 : ∀ x ∉ s, translatedWeight D φ (fun w => (g w).im) t x = 0 :=
    fun x hx => by simp [translatedWeight, hs x hx]
  rw [tsum_eq_sum h0, tsum_eq_sum h1, tsum_eq_sum h2, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold complexWeight translatedWeight
  simp only [div_eq_mul_inv, Complex.ofReal_mul]
  conv_lhs => rw [← re_add_im (g (D.multiheight x - t))]
  ring

omit [NormedSpace ℝ V] [NormedAddCommGroup V] in
theorem integral_parts {dt : Measure V} {g : V → ℂ} (hi : Integrable g dt) :
    ((∫ w, (g w).re ∂dt : ℝ) : ℂ) + ((∫ w, (g w).im ∂dt : ℝ) : ℂ) * I = ∫ w, g w ∂dt := by
  have hr : (∫ w, (g w).re ∂dt) = (∫ w, g w ∂dt).re := integral_re hi
  have hm : (∫ w, (g w).im ∂dt) = (∫ w, g w ∂dt).im := integral_im hi
  rw [hr, hm, re_add_im]

end Manin
