import HilbertMixedFubini

/-! §25. Inverting the torus coordinate preserves the two normalization
properties used by the identity-cell computation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
variable (ν : Measure (fieldAt w))

theorem mixed_inv_dilation
    (inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
    (a : K) (ha : a ≠ 0) :
    MeasurePreserving (fun z => a*z) (ν.map (fun z => z⁻¹)) (ν.map (fun z => z⁻¹)) := by
  have hm := inv a⁻¹ (inv_ne_zero ha)
  have he : (fun z : K => a*z) ∘ (fun z => z⁻¹) =
      (fun z => z⁻¹) ∘ (fun z : K => a⁻¹*z) := by
    funext z
    simp [Function.comp_def,mul_inv_rev,mul_comm]
  have hf := (inv a ha).measurable
  refine ⟨hf,?_⟩
  rw [Measure.map_map hf measurable_inv,he,← Measure.map_map measurable_inv hm.measurable,hm.map_eq]

theorem mixed_inv_units (mass : ν (unitShell w) = 1) :
    (ν.map (fun z => z⁻¹)) (unitShell w) = 1 := by
  have hs : MeasurableSet (unitShell w) := (isClosed_eq continuous_norm continuous_const).measurableSet
  have he : (fun z : K => z⁻¹) ⁻¹' unitShell w = unitShell w := by
    ext z
    change ‖z⁻¹‖ = 1 ↔ ‖z‖ = 1
    rw [norm_inv,inv_eq_one]
  rw [Measure.map_apply measurable_inv hs,he,mass]

end QuadraticTwists.Hilbert.Hecke
