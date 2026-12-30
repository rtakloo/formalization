import Manin.Scale
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Constant tests in the height distribution

Takloo-Bighash, Tanimoto and Tschinkel, arXiv:2612.37749v1, pp. 2–4.
Only the specialization of Theorem 2, equation (5), is proved here.
-/

open Filter MeasureTheory
open scoped Topology

namespace Manin

/-- Abstract input for the counting step. In the application, `P` is the open
orbit's rational points, `A` is the adelic space, and `V` is the real dual
Picard space. Use the Tamagawa measure restricted to the closure of rational
points and the slice measure pushed forward to `V` for `omega` and `sigma`.
Constructing these objects and identifying their normalizations remain open. -/
structure CountingData (P A V : Type*) [MeasurableSpace A] [MeasurableSpace V] where
  height : P → ℝ
  height_pos : ∀ x, 0 < height x
  window : ℝ → Finset P
  mem_window : ∀ B x, x ∈ window B ↔ height x ≤ B
  adelic : P → A
  multiheight : P → V
  b : ℕ
  b_pos : 0 < b
  beta : ℝ
  omega : Measure A
  sigma : Measure V
  omega_finite : IsFiniteMeasure omega
  sigma_finite : IsFiniteMeasure sigma

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- Total mass of the slice measure, equation (2). -/
noncomputable def CountingData.alpha (D : CountingData P A V) : ℝ := D.sigma.real Set.univ

/-- Total mass of the restricted adelic measure. -/
noncomputable def CountingData.tau (D : CountingData P A V) : ℝ := D.omega.real Set.univ

variable [TopologicalSpace A] [TopologicalSpace V] [SMul ℝ V]

/-- Open paper input, equation (5) with the stated removal of the compact
support requirement on the second test. This is a predicate on given data. -/
def Formula5 (D : CountingData P A V) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ →
    Tendsto (fun B : ℝ =>
      (∑ x ∈ D.window B, φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x)) /
        (scale D.b B : ℂ))
      atTop (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * (∫ v, ψ v ∂D.sigma)))

/-- Taking both continuous tests equal to one in (5) gives the normalized
counting limit. Positivity of the leading constant is a separate question. -/
theorem normalizedCount_of_formula5 {D : CountingData P A V} (h5 : Formula5 D) :
    Tendsto (fun B : ℝ => ((D.window B).card : ℝ) / scale D.b B)
      atTop (𝓝 (D.alpha * D.beta * D.tau)) := by
  apply Filter.tendsto_ofReal_iff.mp
  rw [mul_assoc, mul_comm D.alpha]
  simpa [CountingData.alpha, CountingData.tau, integral_const, Complex.real_smul] using
    h5 (fun _ => 1) (fun _ => 1) continuous_const continuous_const

end Manin
