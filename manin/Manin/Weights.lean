import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases

/-! §4, p. 31. Encode a complex weight z dominated by m through the three
nonnegative weights m, m + Re z, m + Im z. The coefficients that recover z
are fixed independently of the test, the interval and the cutoff. -/

namespace Manin

open MeasureTheory Complex

noncomputable def component : Fin 3 → ℂ →L[ℝ] ℝ := ![0, reCLM, imCLM]

noncomputable def recovery : Fin 3 → ℂ := ![-1 - I, 1, I]

theorem component_nonneg (j : Fin 3) {m : ℝ} {z : ℂ} (h : ‖z‖ ≤ m) :
    0 ≤ m + component j z := by
  have hr := (abs_le.mp ((abs_re_le_norm z).trans h)).1
  have hi := (abs_le.mp ((abs_im_le_norm z).trans h)).1
  have hm := (norm_nonneg z).trans h
  fin_cases j
  · simpa [component] using hm
  · simpa [component, add_comm] using (neg_le_iff_add_nonneg.mp hr)
  · simpa [component, add_comm] using (neg_le_iff_add_nonneg.mp hi)

theorem recover_components (m : ℝ) (z : ℂ) :
    z = ∑ j : Fin 3, recovery j * ((m + component j z : ℝ) : ℂ) := by
  simp [Fin.sum_univ_succ, component, recovery]
  calc
    _ = (z.re : ℂ) + (z.im : ℂ) * I := (re_add_im z).symm
    _ = _ := by ring

theorem sum_component {P : Type*} (s : Finset P) (m : P → ℝ) (z : P → ℂ)
    (g : P → ℝ) (j : Fin 3) :
    ∑ x ∈ s, (m x + component j (z x)) * g x =
      (∑ x ∈ s, m x * g x) + component j (∑ x ∈ s, g x • z x) := by
  simp only [add_mul, Finset.sum_add_distrib, map_sum, map_smul, smul_eq_mul]
  simp only [mul_comm]

theorem integral_component {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} {z : X → ℂ} (hm : Integrable m μ) (hz : Integrable z μ)
    (j : Fin 3) :
    (∫ x, m x + component j (z x) ∂μ) =
      (∫ x, m x ∂μ) + component j (∫ x, z x ∂μ) := by
  rw [integral_add hm ((component j).integrable_comp hz), (component j).integral_comp_comm hz]

end Manin
