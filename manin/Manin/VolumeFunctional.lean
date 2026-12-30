import Manin.VolumeBound
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §3, Proposition 3.1. The box bound makes the translated twisted
integrals uniformly bounded linear functionals of the adelic test. -/

namespace Manin

open MeasureTheory Filter

variable {Y W A : Type*} [MeasurableSpace Y] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A]
    {ν : Measure Y} {u : Y → W} {χ : Y → ℂ} {ξ : Y → A} {ψ : W → ℂ}
    (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hχ : Measurable χ) (hn : ∀ y, ‖χ y‖ ≤ 1) (hξ : Measurable ξ)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ)

include hb hu hχ hn hξ hc hk

theorem volume_test_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : W) (f : C(A, ℂ)),
      Integrable (fun y => f (ξ y) * χ y * ψ (u y - t)) ν ∧
      ‖∫ y, f (ξ y) * χ y * ψ (u y - t) ∂ν‖ ≤ M * ‖f‖ := by
  obtain ⟨M, hM, hm⟩ := box_test_majorant (ξ := fun _ : Y => ())
    hb hu (φ := fun _ => (1 : ℂ)) continuous_const hc.norm
      (hk.comp_left (g := fun z : ℂ => ‖z‖) norm_zero)
  refine ⟨M, hM, fun t f => ?_⟩
  obtain ⟨g, hi, hle, hg⟩ := hm t
  have ht : Measurable (fun y => u y - t) :=
    (continuous_id.sub continuous_const).measurable.comp hu
  have hmeas : Measurable (fun y => f (ξ y) * χ y * ψ (u y - t)) :=
    ((f.continuous.measurable.comp hξ).mul hχ).mul (hc.measurable.comp ht)
  have hdom : ∀ᵐ y ∂ν, ‖f (ξ y) * χ y * ψ (u y - t)‖ ≤ g y * ‖f‖ := by
    refine Eventually.of_forall fun y => ?_
    have hψ : ‖ψ (u y - t)‖ ≤ g y := by
      simpa only [one_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm] using hg y
    rw [norm_mul, norm_mul, mul_comm (g y)]
    exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (hn y)).trans
      (f.norm_coe_le_norm _)) hψ (norm_nonneg _) (norm_nonneg _)
  refine ⟨(hi.mul_const ‖f‖).mono' hmeas.aestronglyMeasurable hdom,
    (norm_integral_le_of_norm_le (hi.mul_const ‖f‖) hdom).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

theorem integrable_volume_test (t : W) (f : C(A, ℂ)) :
    Integrable (fun y => f (ξ y) * χ y * ψ (u y - t)) ν := by
  obtain ⟨_, _, h⟩ := volume_test_bound hb hu hχ hn hξ hc hk
  exact (h t f).1

theorem exists_volume_functional :
    ∃ M : ℝ, ∃ L : W → (C(A, ℂ) →L[ℂ] ℂ), (∀ t, ‖L t‖ ≤ M) ∧
      ∀ t f, L t f = ∫ y, f (ξ y) * χ y * ψ (u y - t) ∂ν := by
  obtain ⟨M, hM, h⟩ := volume_test_bound hb hu hχ hn hξ hc hk
  let T (t : W) : C(A, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, f (ξ y) * χ y * ψ (u y - t) ∂ν
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (h t f).1 (h t g).1
      map_smul' := by
        intro c f
        change (∫ y, c * f (ξ y) * χ y * ψ (u y - t) ∂ν) =
          c * ∫ y, f (ξ y) * χ y * ψ (u y - t) ∂ν
        rw [← integral_const_mul]
        simp only [mul_assoc] }
  have hT (t : W) (f : C(A, ℂ)) : ‖T t f‖ ≤ M * ‖f‖ := (h t f).2
  exact ⟨M, fun t => (T t).mkContinuous M (hT t),
    fun t => (T t).mkContinuous_norm_le hM (hT t), fun _ _ => rfl⟩

end Manin
