import Manin.UniformMeasure
import Manin.PartitionVariation

/-! §3. Uniform estimates on sets suffice to obtain a limit measure
in the total variation norm, expressed using all finite partitions. -/

namespace Manin

open MeasureTheory Filter

variable {X ι : Type*} [MeasurableSpace X] [SemilatticeSup ι] [Nonempty ι]

def VariationLimit (m : ι → ComplexMeasure X) (μ : ComplexMeasure X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, PartitionVariationLE (m i - μ) ε

omit [Nonempty ι] in
theorem variationLimit_of_uniform {m : ι → ComplexMeasure X} {μ : ComplexMeasure X}
    (h : UniformSetLimit m μ) : VariationLimit m μ := by
  intro ε he
  filter_upwards [h (ε / 4) (by positivity)] with i hi
  have hb : ∀ s, MeasurableSet s → ‖(m i - μ) s‖ ≤ ε / 4 := hi
  have hv := partitionVariationLE_of_bound hb
  rwa [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at hv

theorem exists_variationLimit {m : ι → ComplexMeasure X} (h : UniformSetCauchy m) :
    ∃ μ : ComplexMeasure X, UniformSetLimit m μ ∧ VariationLimit m μ := by
  obtain ⟨μ,hμ⟩ := exists_complexMeasure_of_uniformSetCauchy h
  exact ⟨μ,hμ,variationLimit_of_uniform hμ⟩

end Manin
