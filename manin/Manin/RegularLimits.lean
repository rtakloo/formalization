import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Complex.Basic

/-! Lemma 3.3, Steps 2–3. Stability of translated limits under operator
norm limits of regularizing operators. Realizing the operators by
convolution and proving convergence of the Euler factors are separate. -/

namespace Manin

open Filter Topology
open scoped BoundedContinuousFunction

variable {W : Type*} [TopologicalSpace W] [Preorder W] [Zero W]

/-- The action on constants determines the multiplier of translated limits. -/
def PreservesBoxLimit (A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) : Prop :=
  (∀ w, A 1 w = A 1 0) ∧ ∀ (F : W →ᵇ ℂ) (z : ℂ), Tendsto F atTop (𝓝 z) →
    Tendsto (A F) atTop (𝓝 (A 1 0 * z))

variable {A B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)}

/-- Evaluation at all points is controlled by one supremum norm. -/
theorem isClosed_preservesBoxLimit (W : Type*) [TopologicalSpace W] [Preorder W] [Zero W] :
    IsClosed {A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) | PreservesBoxLimit A} := by
  have hc (F : W →ᵇ ℂ) :
      Continuous (fun A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) => A F) :=
    continuous_id.clm_apply continuous_const
  have he (w : W) :
      Continuous (fun A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) => A 1 w) :=
    BoundedContinuousFunction.continuous_eval_const.comp (hc 1)
  apply closure_subset_iff_isClosed.mp
  intro A hA
  constructor
  · intro w
    exact closure_minimal (fun B hB => hB.1 w) (isClosed_eq (he w) (he 0)) hA
  · intro F z hF
    have heq : Equicontinuous (fun (w : W) (B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) => B F w) := by
      intro B
      apply Metric.equicontinuousAt_iff_right.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp ((hc F).tendsto B) ε hε] with C hC w
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist w)
        ((dist_comm _ _).trans_lt hC)
    exact closure_minimal (fun B hB => hB.2 F z hF)
      (heq.isClosed_setOf_tendsto ((he 0).mul continuous_const)) hA

theorem preservesBoxLimit_id (W : Type*) [TopologicalSpace W] [Preorder W] [Zero W] :
    PreservesBoxLimit (ContinuousLinearMap.id ℂ (W →ᵇ ℂ)) := by
  refine ⟨fun _ => rfl, fun F z h => ?_⟩
  change Tendsto F atTop (𝓝 ((1 : ℂ) * z))
  rwa [one_mul]

theorem preservesBoxLimit_add (hA : PreservesBoxLimit A) (hB : PreservesBoxLimit B) :
    PreservesBoxLimit (A + B) := by
  constructor
  · intro w
    exact congrArg₂ (· + ·) (hA.1 w) (hB.1 w)
  · intro F z h
    change Tendsto (fun w => A F w + B F w) atTop (𝓝 ((A 1 0 + B 1 0) * z))
    rw [add_mul]
    exact (hA.2 F z h).add (hB.2 F z h)

theorem preservesBoxLimit_smul (c : ℂ) (hA : PreservesBoxLimit A) :
    PreservesBoxLimit (c • A) := by
  constructor
  · intro w
    exact congrArg (c * ·) (hA.1 w)
  · intro F z h
    change Tendsto (fun w => c * A F w) atTop (𝓝 (c * A 1 0 * z))
    rw [mul_assoc]
    exact (hA.2 F z h).const_mul c

omit [Preorder W] in
/-- Multiplication of masses needs only the inner operator to preserve constants. -/
theorem boxMass_comp_apply (A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) (hB : ∀ w, B 1 w = B 1 0)
    (w : W) : (A.comp B) 1 w = A 1 w * B 1 0 := by
  have hb : B 1 = B 1 0 • (1 : W →ᵇ ℂ) := by
    ext w
    change B 1 w = B 1 0 * (1 : ℂ)
    rw [mul_one, hB w]
  conv_lhs => rw [ContinuousLinearMap.comp_apply, hb, map_smul]
  exact mul_comm (B 1 0) (A 1 w)

omit [Preorder W] in
theorem boxMass_comp (A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) (hB : ∀ w, B 1 w = B 1 0) :
    (A.comp B) 1 0 = A 1 0 * B 1 0 :=
  boxMass_comp_apply A hB 0

theorem preservesBoxLimit_comp (hA : PreservesBoxLimit A) (hB : PreservesBoxLimit B) :
    PreservesBoxLimit (A.comp B) := by
  constructor
  · intro w
    rw [boxMass_comp_apply A hB.1 w, hA.1 w, boxMass_comp A hB.1]
  · intro F z h
    rw [boxMass_comp A hB.1, mul_assoc]
    exact hA.2 (B F) _ (hB.2 F z h)

end Manin
