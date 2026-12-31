import Manin.RelativeMixed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.Discrete

/-! Section 9. The mixed measure is Haar. Only the discrete
coordinate is required to have a countable underlying type. -/
namespace Manin

open MeasureTheory

variable {T N G : Type*} [TopologicalSpace T] [TopologicalSpace N] [TopologicalSpace G]
    [MeasurableSpace T] [MeasurableSpace N] [MeasurableSpace G]
    [BorelSpace T] [BorelSpace N] [BorelSpace G] [Countable T] [DiscreteTopology T]
    (e : T × N ≃ₜ G) (dn : Measure N)

theorem relative_mixed_finite [IsFiniteMeasureOnCompacts dn] :
    IsFiniteMeasureOnCompacts (((Measure.count : Measure T).prod dn).map e) := by
  letI : IsFiniteMeasureOnCompacts (Measure.count : Measure T) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  exact IsFiniteMeasureOnCompacts.map _ e

theorem relative_mixed_positive [SFinite dn] [dn.IsOpenPosMeasure] :
    (((Measure.count : Measure T).prod dn).map e).IsOpenPosMeasure := by
  letI : (Measure.count : Measure T).IsOpenPosMeasure :=
    ⟨fun _ _ h => Measure.count_ne_zero_iff.mpr h⟩
  exact e.continuous.isOpenPosMeasure_map e.surjective

theorem relative_mixed_haar [Group T] [Group N] [Group G]
    [MeasurableMul N] [MeasurableMul G] [SFinite dn] [dn.IsHaarMeasure]
    {c : T → N → N} (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m)) :
    (((Measure.count : Measure T).prod dn).map e).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := relative_mixed_finite e dn
  toIsOpenPosMeasure := relative_mixed_positive e dn
  toIsMulLeftInvariant := relative_mixed_invariant e.toMeasurableEquiv dn hmul

/-- The subgroup action instances used in the uniform unfolding theorem
come directly from measurable multiplication and left invariance. -/
theorem relative_mixed_actions {H : Type*} [Group H] [MeasurableSpace H]
    [MeasurableMul H] (Δ : Subgroup H) (μ : Measure H) [μ.IsMulLeftInvariant] :
    MeasurableSMul Δ H ∧ SMulInvariantMeasure Δ H μ :=
  ⟨inferInstance,inferInstance⟩

end Manin
