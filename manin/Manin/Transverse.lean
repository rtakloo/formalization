import Manin.Products
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma

/-! §4 of arXiv:2612.37749v1, pp. 30–31. Average over a transverse
space W in the proof of (4.8). The identities hold for any additive
Haar measure on W, including when W has dimension zero. Identifying
the measure compatible with the Picard lattice is a separate step. -/

namespace Manin

open MeasureTheory

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Insert the translated transverse bump into the finite sum, keeping the
rescaled Picard test inside. Integration supplies the power of log B. -/
noncomputable def transverseSum (D : CountingData P A V) (e : V ≃L[ℝ] W × ℝ)
    (φ : A → ℂ) (ψ : V → ℂ) (q : ℝ → ℝ) (ρ : W → ℝ) (R B : ℝ) (v : W) : ℂ :=
  ∑ x ∈ D.window (B * Real.exp R), φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
    ((q (Real.log (D.height x) - Real.log B) / D.height x : ℝ) : ℂ) *
    (ρ ((e (D.multiheight x)).1 - Real.log B • v) : ℂ)

variable [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

/-- Normalize a nonnegative compactly supported bump for the specified measure. -/
theorem exists_transverse_bump (ν : Measure W) [ν.IsAddHaarMeasure] :
    ∃ ρ : W → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧ (∀ w, 0 ≤ ρ w) ∧
      (∫ w, ρ w ∂ν) = 1 := by
  obtain ⟨f, hc, hn, h0⟩ := exists_continuous_nonneg_pos (0 : W)
  have hp : 0 < ∫ w, f w ∂ν :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn h0
  refine ⟨fun w => f w / (∫ t, f t ∂ν), f.continuous.div_const _, ?_,
    fun w => div_nonneg (hn w) hp.le, ?_⟩
  · exact hc.comp_left (g := fun r => r / (∫ t, f t ∂ν)) (zero_div _)
  · rw [integral_div, div_self hp.ne']

variable {ν : Measure W} [ν.IsAddHaarMeasure]

theorem integrable_shifted_bump {ρ : W → ℝ} (hi : Integrable ρ ν) (u : W)
    {L : ℝ} (hL : 0 < L) : Integrable (fun v => ρ (u - L • v)) ν :=
  (hi.comp_sub_left u).comp_smul hL.ne'

/-- The translate has no effect on the integral. In dimension zero the
dilation factor is one regardless of the mass assigned to the point. -/
theorem integral_shifted_bump {ρ : W → ℝ} (hn : (∫ w, ρ w ∂ν) = 1) (u : W)
    {L : ℝ} (hL : 0 < L) :
    (∫ v, ρ (u - L • v) ∂ν) = (L ^ Module.finrank ℝ W)⁻¹ := by
  simpa only [integral_sub_left_eq_self, hn, smul_eq_mul, mul_one] using
    Measure.integral_comp_smul_of_nonneg ν (fun w => ρ (u - w)) L (hR := hL.le)

theorem integrable_transverseSum (D : CountingData P A V) (e : V ≃L[ℝ] W × ℝ)
    (φ : A → ℂ) (ψ : V → ℂ) (q : ℝ → ℝ) {ρ : W → ℝ} {R B : ℝ}
    (hi : Integrable ρ ν) (hB : 1 < B) :
    Integrable (transverseSum D e φ ψ q ρ R B) ν := by
  unfold transverseSum
  refine integrable_finset_sum _ fun x _ => ?_
  exact ((integrable_shifted_bump hi (e (D.multiheight x)).1
    (Real.log_pos hB)).ofReal (𝕜 := ℂ)).const_mul _

/-- Exact recovery of the normalized finite sum. No convergence assumption
or regularity of the test functions is required for this identity. -/
theorem integral_transverseSum (D : CountingData P A V) (e : V ≃L[ℝ] W × ℝ)
    (φ : A → ℂ) (ψ : V → ℂ) (q : ℝ → ℝ) {ρ : W → ℝ} {R B : ℝ}
    (hi : Integrable ρ ν) (hn : (∫ w, ρ w ∂ν) = 1)
    (hd : Module.finrank ℝ W = D.b - 1) (hB : 1 < B) :
    (∫ v, transverseSum D e φ ψ q ρ R B v ∂ν) = productSum D φ ψ q R B := by
  unfold transverseSum productSum
  rw [integral_finset_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_complex_ofReal,
      integral_shifted_bump hn _ (Real.log_pos hB), hd, Complex.ofReal_inv, ← div_eq_mul_inv]
  · intro x _
    exact ((integrable_shifted_bump hi (e (D.multiheight x)).1
      (Real.log_pos hB)).ofReal (𝕜 := ℂ)).const_mul _

end Manin
