import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators

/-! §8, Lemma 8.1. Nonnegative twists and extraction of cancellation.
The three real Tauberian asymptotics with common residue remain inputs. -/

namespace Manin

open Filter Topology

variable {P : Type*} {χ : P → ℂ}

/-- Nonnegative coefficients for all three Dirichlet series. -/
theorem hecke_twist_nonneg (hχ : ∀ i, ‖χ i‖ = 1) {c : ℂ}
    (hc : c ∈ ({0, 1, Complex.I} : Set ℂ)) (i : P) : 0 ≤ 1 + (c * χ i).re := by
  have hcn : ‖c‖ ≤ 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl <;> simp
  have hle : |(c * χ i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by
    rwa [norm_mul, hχ i, mul_one])
  simpa only [add_comm] using neg_le_iff_add_nonneg.mp (abs_le.mp hle).1

/-- The zero twist counts the window. The unit twist detects the real
part, and subtracting the imaginary twist from the zero twist detects
the imaginary part since Re(i z) = -Im(z). -/
theorem tendsto_hecke_split {W : ℝ → Finset P} {ρ : ℝ}
    (h : ∀ c ∈ ({0, 1, Complex.I} : Set ℂ),
      Tendsto (fun X : ℝ => (∑ i ∈ W X, (1 + (c * χ i).re)) / X) atTop (𝓝 ρ)) :
    Tendsto (fun X : ℝ => ((W X).card : ℝ) / X) atTop (𝓝 ρ) ∧
    Tendsto (fun X : ℝ => (∑ i ∈ W X, χ i) / (X : ℂ)) atTop (𝓝 0) := by
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have hI := h Complex.I (by simp)
  refine ⟨by simpa using h0, ?_⟩
  let F (X : ℝ) := (∑ i ∈ W X, χ i) / (X : ℂ)
  have hr : Tendsto (fun X => (F X).re) atTop (𝓝 0) := by
    simpa only [F, Complex.div_ofReal_re, Complex.re_sum, ← sub_div,
      ← Finset.sum_sub_distrib, one_mul, zero_mul, Complex.zero_re, add_zero,
      add_sub_cancel_left, sub_self] using h1.sub h0
  have hi : Tendsto (fun X => (F X).im) atTop (𝓝 0) := by
    simpa only [F, Complex.div_ofReal_im, Complex.im_sum, ← sub_div,
      ← Finset.sum_sub_distrib, Complex.I_mul_re, zero_mul, Complex.zero_re,
      add_zero, ← sub_eq_add_neg, sub_sub_cancel, sub_self] using h0.sub hI
  simpa only [Complex.re_add_im, Complex.ofReal_zero, zero_mul, zero_add] using
    (Filter.tendsto_ofReal_iff.mpr hr).add
      ((Filter.tendsto_ofReal_iff.mpr hi).mul_const Complex.I)

end Manin
