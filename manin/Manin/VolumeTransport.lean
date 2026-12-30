import Manin.VolumeBound

/-! Proposition 3.1. Transport of volume bounds and translated tests
from a model measure to a scalar multiple of its pushforward. -/

namespace Manin
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup W] [MeasurableSpace W] [OpensMeasurableSpace W]
  {p : X → Y} {m : Measure X} {ν : Measure Y} {c : ℝ≥0} {u : Y → W} {u' : X → W}

/-- The same scale factor works for the volumes of all translated balls. -/
theorem volumeBoxBound_transport (hp : Measurable p) (hν : ν = c • m.map p)
    (hu : Measurable u) (hu' : u ∘ p = u') (hb : VolumeBoxBound m u') :
    VolumeBoxBound ν u := by
  intro r
  obtain ⟨M, hM, hMt⟩ := hb r
  refine ⟨(c : ℝ≥0∞) * M, ENNReal.mul_ne_top ENNReal.coe_ne_top hM, fun t => ?_⟩
  rw [hν, Measure.coe_nnreal_smul_apply, Measure.map_apply hp (hu measurableSet_closedBall),
    ← Set.preimage_comp, hu']
  exact mul_le_mul_left' (hMt t) _

/-- Pull back the two factors of the test separately. A general filter includes
the coordinatewise limit at infinity used in Proposition 3.1. -/
theorem tendsto_volume_transport {f : Y → ℂ} {g : X → ℂ} {ψ : W → ℂ}
    {l : Filter W} {b : ℂ} (hp : Measurable p) (hν : ν = c • m.map p)
    (hu : Measurable u) (hu' : u ∘ p = u') (hf : Measurable f) (hg : f ∘ p = g)
    (hψ : Continuous ψ)
    (ht : Tendsto (fun t => ∫ x, g x * ψ (u' x - t) ∂m) l (𝓝 b)) :
    Tendsto (fun t => ∫ y, f y * ψ (u y - t) ∂ν) l (𝓝 ((c : ℂ) * b)) := by
  refine (ht.const_mul (c : ℂ)).congr' (Eventually.of_forall fun t => ?_)
  have hm : Measurable (fun y => f y * ψ (u y - t)) :=
    hf.mul ((hψ.comp (continuous_id.sub continuous_const)).measurable.comp hu)
  dsimp only
  rw [hν, integral_smul_nnreal_measure, integral_map hp.aemeasurable hm.aestronglyMeasurable,
    NNReal.smul_def, Complex.real_smul, ← hu', ← hg]
  rfl

end Manin
