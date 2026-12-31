import Manin.Weights
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Support

/-! Corollary 6.4. Recover a complex test from three nonnegative
windows. The same coefficients work before and after passage to the limit. -/
namespace Manin
open MeasureTheory Filter Topology

noncomputable def nilPart (j : Fin 3) (z : ℂ) : ℝ := ‖z‖ + component j z

theorem nil_part_nonneg (j : Fin 3) (z : ℂ) : 0 ≤ nilPart j z :=
  component_nonneg j le_rfl

variable {D W : Type*} [MeasurableSpace D] {μ : Measure D}
    {F z : D → ℂ}

theorem nil_integral_recovery
    (hi : ∀ j, Integrable (fun x => F x * (nilPart j (z x) : ℂ)) μ) :
    (∫ x, F x * z x ∂μ) =
      ∑ j, recovery j * ∫ x, F x * (nilPart j (z x) : ℂ) ∂μ := by
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun j _ => (hi j).const_mul (recovery j))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  calc
    _ = F x * ∑ j : Fin 3, recovery j * (nilPart j (z x) : ℂ) :=
      congrArg (F x * ·) (recover_components ‖z x‖ (z x))
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

variable [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [Preorder W]
    {dw : Measure W} [IsFiniteMeasureOnCompacts dw] {u : D → W}
    {ψ : W → ℂ} {a b : ℂ}

theorem nil_mean_complex (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (hl : ∀ f : W → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
      (∀ t, Integrable (fun x => F x * (f (u x - t) : ℂ)) μ) ∧
      Tendsto (fun t => ∫ x, F x * (f (u x - t) : ℂ) ∂μ) atTop
        (𝓝 (a * ((∫ w, f w ∂dw : ℝ) : ℂ) * b))) :
    Tendsto (fun t => ∫ x, F x * ψ (u x - t) ∂μ) atTop
      (𝓝 (a * (∫ w, ψ w ∂dw) * b)) := by
  let f := fun j w => nilPart j (ψ w)
  have hfc (j) : Continuous (f j) := hc.norm.add ((component j).continuous.comp hc)
  have hfs (j) : HasCompactSupport (f j) := hs.comp_left (g := nilPart j) (by simp [nilPart])
  have h (j) := hl (f j) (hfc j) (hfs j) (fun _ => nil_part_nonneg j _)
  have hlim := tendsto_finset_sum Finset.univ (fun j _ => (h j).2.const_mul (recovery j))
  have he : (∫ w, ψ w ∂dw) = ∑ j, recovery j * ((∫ w, f j w ∂dw : ℝ) : ℂ) := by
    have hi (j) : Integrable (fun w => (1 : ℂ) * (nilPart j (ψ w) : ℂ)) dw := by
      simpa only [one_mul] using ((hfc j).integrable_of_hasCompactSupport (μ := dw) (hfs j)).ofReal
    simpa only [one_mul, integral_complex_ofReal] using
      (nil_integral_recovery (F := fun _ => 1) (z := ψ) hi)
  rw [he, Finset.mul_sum, Finset.sum_mul]
  have ht : (∑ j, a * (recovery j * ((∫ w, f j w ∂dw : ℝ) : ℂ)) * b) =
      ∑ j, recovery j * (a * ((∫ w, f j w ∂dw : ℝ) : ℂ) * b) := by
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [ht]
  exact hlim.congr' (Eventually.of_forall fun t =>
    (nil_integral_recovery (z := fun x => ψ (u x - t)) (fun j => (h j).1 t)).symm)

end Manin
