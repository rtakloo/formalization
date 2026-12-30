import Manin.Convolution
import Manin.RegularLimits

/-! §3. A finite weighted convolution preserves a translated limit
without any support or sign condition on its shifts. -/

namespace Manin

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

variable {W Y : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Y] {μ : Measure Y} {u : Y → W} {χ : Y → ℂ}
    [PartialOrder W] [IsOrderedAddMonoid W] [(atTop : Filter W).IsCountablyGenerated]

theorem preservesBoxLimit_boxOperator (hu : Measurable u) (hχ : Integrable χ μ) :
    PreservesBoxLimit (boxOperator hu hχ) := by
  refine ⟨fun w => (boxOperator_mass hu hχ w).trans (boxOperator_mass hu hχ 0).symm, ?_⟩
  intro F z hz
  rw [boxOperator_mass, ← integral_mul_const]
  change Tendsto (fun t => ∫ y, χ y * F (t - u y) ∂μ) atTop (𝓝 (∫ y, χ y * z ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖χ y‖ * ‖F‖)
    (Eventually.of_forall fun t => (integrable_shifted_box hu hχ F t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (norm_shifted_box χ u F t))
    (hχ.norm.mul_const ‖F‖) (Eventually.of_forall fun y => ?_)
  have ht : Tendsto (fun t => t - u y) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b + u y)] with t ht
    exact le_sub_iff_add_le.mpr ht
  exact (hz.comp ht).const_mul (χ y)

end Manin
