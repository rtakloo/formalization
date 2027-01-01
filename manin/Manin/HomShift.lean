import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-! Proposition 13.1. The coordinate is a₀(y) minus the character
logarithm. Keep the base and normalized kernel coordinates fixed. -/
namespace Manin
open MeasureTheory

variable {Y A Q G : Type*} [MeasurableSpace Y] [AddCommGroup A] [MeasurableSpace A]
    [MeasurableSub₂ A] [MeasurableAdd A] [MeasurableNeg A] [MeasurableSpace Q] [MeasurableSpace G]
    (ν : Measure Y) [SFinite ν] (da : Measure A) [SFinite da]
    [da.IsAddLeftInvariant] [da.IsNegInvariant] (π : Measure Q) [SFinite π]
    {a₀ : Y → A}

theorem hom_character_shift (ha : Measurable a₀) :
    MeasurePreserving (fun x : (Y × A) × Q => ((x.1.1,a₀ x.1.1 - x.1.2),x.2))
      ((ν.prod da).prod π) ((ν.prod da).prod π) := by
  have h : MeasurePreserving (fun x : Y × A => (x.1,a₀ x.1 - x.2))
      (ν.prod da) (ν.prod da) :=
    (MeasurePreserving.id ν).skew_product (g := fun y a => a₀ y - a)
      ((ha.comp measurable_fst).sub measurable_snd)
      (Filter.Eventually.of_forall fun y => (Measure.measurePreserving_sub_left da (a₀ y)).map_eq)
  exact h.prod (MeasurePreserving.id π)

theorem hom_character_map (ha : Measurable a₀)
    {s : (Y × A) × Q → G} (hs : Measurable s) :
    ((ν.prod da).prod π).map (fun x => s ((x.1.1,a₀ x.1.1 - x.1.2),x.2)) =
      ((ν.prod da).prod π).map s := by
  have h := hom_character_shift ν da π ha
  exact (Measure.map_map hs h.measurable).symm.trans (congrArg (Measure.map s) h.map_eq)

end Manin
