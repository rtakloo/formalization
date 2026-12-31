import Manin.TorusControl
import Manin.TorusCutoff

/-! Proposition 8.4. Absolute integrability and uniform control hold for
every translate, including a fixed enlargement of the test window. -/

namespace Manin
open MeasureTheory Filter

variable {H L W V Y : Type*} [TopologicalSpace H] [CompactSpace H]
    [MeasurableSpace H] [MeasurableSpace L] [NormedAddCommGroup L]
    [NormedSpace ℝ L] [BorelSpace L] [LocallyCompactSpace L]
    [OpensMeasurableSpace (H × L)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Y] {ν : Measure Y} {u : Y → W} {a : Y → H}
    {φ : Y → ℂ} {B : ℝ} {ψ : V → ℂ} {Φ : H × L → ℂ}

theorem torus_absolute (D : W ≃L[ℝ] V × L) (hb : VolumeBoxBound ν u)
    (hu : Measurable u) (ha : Measurable a) (hφ : Measurable φ)
    (hB : ∀ y, ‖φ y‖ ≤ B) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) :
    ∃ M : ℝ, ∀ t : V,
      Integrable (fun y => Φ (a y,(D (u y)).2) * (φ y * ψ ((D (u y)).1 - t))) ν ∧
      (∫ y, ‖Φ (a y,(D (u y)).2) * (φ y * ψ ((D (u y)).1 - t))‖ ∂ν) ≤ M := by
  obtain ⟨b,hb',hbk,_,h1⟩ := exists_torus_cutoff hc
  letI : CompactSpace ↥(tsupport b) := isCompact_iff_compactSpace.mp hbk
  let f := torusCutoffRestrict b hΦ
  obtain ⟨M,hM⟩ := torus_control D hb hu hφ hB hb' hbk hψ hk
  refine ⟨M * ‖f‖,fun t => ?_⟩
  let A (y : Y) := (a y,(D (u y)).2)
  let w (y : Y) := φ y * ψ ((D (u y)).1 - t)
  have hA : Measurable A := ha.prodMk (D.continuous.snd.measurable.comp hu)
  have hw : Measurable w :=
    hφ.mul ((hψ.comp (D.continuous.fst.sub continuous_const)).measurable.comp hu)
  have h : Measurable (fun y => Φ (A y) * w y) := (hΦ.measurable.comp hA).mul hw
  have hd (y : Y) : ‖Φ (A y) * w y‖ ≤ (‖b (A y).2‖ * ‖w y‖) * ‖f‖ := by
    rw [← torusCutoff_restrict b hΦ h1, norm_mul, mul_comm _ ‖f‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (torusCutoff_norm_le b f (A y)) (norm_nonneg _)
  obtain ⟨hi,hl⟩ := hM t
  have hI := (hi.mul_const ‖f‖).mono' h.aestronglyMeasurable (Eventually.of_forall hd)
  refine ⟨hI,(integral_mono hI.norm (hi.mul_const ‖f‖) hd).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

end Manin
