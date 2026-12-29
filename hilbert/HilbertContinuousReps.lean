import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos

/-! §24. On a subspace of L² with continuous representatives and
full support of the measure, the representatives are unique and
their simultaneous evaluation is linear at every point. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} (V : Submodule ℂ (Lp ℂ 2 μ))

def ContinuousReps : Prop :=
  ∀ v : V, ∃ f : Y → ℂ, Continuous f ∧ ⇑v.val =ᵐ[μ] f

variable [μ.IsOpenPosMeasure] (h : ContinuousReps V)

def evaluation (y : Y) : V →ₗ[ℂ] ℂ where
  toFun v := (h v).choose y
  map_add' := by
    intro v w
    have he : (h (v+w)).choose = (h v).choose + (h w).choose := by
      refine Measure.eq_of_ae_eq (μ:=μ) ?_ (h _).choose_spec.1
        ((h v).choose_spec.1.add (h w).choose_spec.1)
      exact (h (v+w)).choose_spec.2.symm.trans ((Lp.coeFn_add v.val w.val).trans
        ((h v).choose_spec.2.add (h w).choose_spec.2))
    exact congrFun he y
  map_smul' := by
    intro c v
    have he : (h (c • v)).choose = c • (h v).choose := by
      refine Measure.eq_of_ae_eq (μ:=μ) ?_ (h _).choose_spec.1
        ((continuous_const (y:=c)).smul (h v).choose_spec.1)
      exact (h (c • v)).choose_spec.2.symm.trans ((Lp.coeFn_smul c v.val).trans
        ((h v).choose_spec.2.const_smul c))
    exact congrFun he y

theorem evaluation_cont (v : V) :
    Continuous (fun y => evaluation V h y v) := (h v).choose_spec.1

theorem evaluation_ae (v : V) :
    ∀ᵐ y ∂μ, V.subtypeₗᵢ v y = evaluation V h y v := (h v).choose_spec.2

theorem evaluation_unique (v : V) {f : Y → ℂ} (hf : Continuous f)
    (he : ⇑v.val =ᵐ[μ] f) : (fun y => evaluation V h y v) = f :=
  Measure.eq_of_ae_eq ((h v).choose_spec.2.symm.trans he) (evaluation_cont V h v) hf

end QuadraticTwists.Hilbert.Hecke
