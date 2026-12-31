import Manin.TorusWindow
import Manin.VolumeBound

/-! Proposition 8.4. The translated product of the boundary test and the
logarithmic cutoff has uniformly bounded mass. -/

namespace Manin

open MeasureTheory Filter

variable {W V L Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Y]
    {ν : Measure Y} {u : Y → W} {φ : Y → ℂ} {B : ℝ} {b : L → ℝ} {ψ : V → ℂ}

theorem torus_control (D : W ≃L[ℝ] V × L) (hbox : VolumeBoxBound ν u)
    (hu : Measurable u) (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (hb : Continuous b) (hbk : HasCompactSupport b)
    (hψ : Continuous ψ) (hψk : HasCompactSupport ψ) :
    ∃ M : ℝ, ∀ t : V,
      Integrable (fun y => ‖b (D (u y)).2‖ * ‖φ y * ψ ((D (u y)).1 - t)‖) ν ∧
      (∫ y, ‖b (D (u y)).2‖ * ‖φ y * ψ ((D (u y)).1 - t)‖ ∂ν) ≤ M := by
  let g : L → ℂ := fun l => (b l : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hb
  have hgk : HasCompactSupport g :=
    hbk.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have hc := continuous_torusWindow D hψ hg
  have hk := compact_torusWindow D hψk hgk
  obtain ⟨M, _, hm⟩ := box_test_majorant (ξ := fun _ : Y => ()) hbox hu
    (φ := fun _ => (B : ℂ)) continuous_const hc.norm
      (hk.comp_left (g := fun z : ℂ => ‖z‖) norm_zero)
  refine ⟨M, fun t => ?_⟩
  obtain ⟨f, hf, hfM, hdom⟩ := hm (D.symm (t, 0))
  let F : Y → ℂ := fun y => φ y * torusWindow D ψ g (u y - D.symm (t, 0))
  have ht : Measurable (fun y => u y - D.symm (t, 0)) :=
    (continuous_id.sub continuous_const).measurable.comp hu
  have hF : Measurable F := hφ.mul (hc.measurable.comp ht)
  have hle (y : Y) : ‖F y‖ ≤ f y := by
    dsimp only [F]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right ((hB y).trans (le_abs_self B)) (norm_nonneg _)).trans ?_
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm] using hdom y
  have hi : Integrable F ν := hf.mono' hF.aestronglyMeasurable (Eventually.of_forall hle)
  have he (y : Y) : ‖b (D (u y)).2‖ * ‖φ y * ψ ((D (u y)).1 - t)‖ = ‖F y‖ := by
    simp only [F, torusWindow_translate, g, norm_mul, Complex.norm_real]
    rw [mul_comm ‖b (D (u y)).2‖, mul_assoc]
  simp_rw [he]
  exact ⟨hi.norm, (integral_mono hi.norm hf hle).trans hfM⟩

end Manin
