import Manin.RestrictedStage
import Manin.StageProjection
import Manin.ExhaustMeasure

/-! §3. Construct the ambient measure and determine each initial
marginal after restriction to the corresponding reference cylinder. -/

namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {S : ∀ i, Set (X i)}

theorem restrictedStage_projection (hp : ∀ i, μ i (S i) ≠ 0) (n : ℕ) :
    (restrictedStage hp n).map (fun x (i : Fin n) => x i) =
      ENNReal.ofReal (referenceTail (fun i => (μ i).real (S i)) n) •
      Measure.pi (fun i : Fin n => μ i) := by
  letI := stageLocal_probability hp n
  unfold restrictedStage
  rw [Measure.map_smul,map_scaled_infinitePi_fin (stageLocal μ S n) μ n
    (fun _ hi => stageLocal_initial hp hi)]

theorem existsUnique_restricted_ambient (hp : ∀ i, μ i (S i) ≠ 0)
    (hS : ∀ i, MeasurableSet (S i)) (hs : Summable fun i => ‖(μ i).real (S i) - 1‖) :
    ∃! M : Measure (∀ i, X i),
      (∀ n, M.restrict (referenceCylinder (fun i (x : ∀ j, X j) => x i) S n) =
        restrictedStage hp n) ∧
      M.restrict (⋃ n, referenceCylinder (fun i (x : ∀ j, X j) => x i) S n) = M :=
  existsUnique_measure_of_exhaustion
    (measurableSet_referenceCylinder (fun i => measurable_pi_apply i) hS)
    (monotone_referenceCylinder _ _) (restrictedStage_support hp hS)
    (restrictedStage_compat hp hS hs)

end Manin
