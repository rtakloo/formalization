import Manin.AtomicShift
import Mathlib.Analysis.SpecificLimits.Normed

/-! Lemma 3.3, Step 2. Two-sided inversion of an elementary factor
by the norm-convergent geometric sum of its weighted translations. -/

namespace Manin

open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

/-- The geometric series of atomic shifts in the operator norm. -/
noncomputable def atomicInverse (w : W) (z : ℂ) : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) :=
  ∑' k : ℕ, atomShift (k • w) (z ^ k)

theorem summable_atomShift (w : W) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => atomShift (k • w) (z ^ k)) := by
  simpa only [atomShift_pow] using
    summable_geometric_of_norm_lt_one (x := atomShift w z) ((norm_atomShift_le w z).trans_lt hz)

theorem one_sub_atomShift_mul_atomicInverse (w : W) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - atomShift w z) * atomicInverse w z = 1 := by
  simpa only [atomicInverse, atomShift_pow] using
    mul_neg_geom_series (atomShift w z) ((norm_atomShift_le w z).trans_lt hz)

theorem atomicInverse_mul_one_sub_atomShift (w : W) {z : ℂ} (hz : ‖z‖ < 1) :
    atomicInverse w z * (1 - atomShift w z) = 1 := by
  simpa only [atomicInverse, atomShift_pow] using
    geom_series_mul_neg (atomShift w z) ((norm_atomShift_le w z).trans_lt hz)

/-- Evaluation at a fixed test and center preserves the convergent series. -/
theorem hasSum_atomicInverse_apply (w : W) {z : ℂ} (hz : ‖z‖ < 1)
    (F : W →ᵇ ℂ) (t : W) :
    HasSum (fun k : ℕ => z ^ k * F (t - k • w)) (atomicInverse w z F t) := by
  let e : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) →+ ℂ :=
    { toFun := fun A => A F t
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous e :=
    BoundedContinuousFunction.continuous_eval_const.comp
      (show Continuous (fun A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) => A F) from
        continuous_id.clm_apply continuous_const)
  have h := (summable_atomShift w hz).hasSum.map e hc
  change HasSum (fun k : ℕ => atomShift (k • w) (z ^ k) F t) (atomicInverse w z F t) at h
  simpa only [atomShift_apply] using h

theorem atomicInverse_apply (w : W) {z : ℂ} (hz : ‖z‖ < 1)
    (F : W →ᵇ ℂ) (t : W) :
    atomicInverse w z F t = ∑' k : ℕ, z ^ k * F (t - k • w) :=
  (hasSum_atomicInverse_apply w hz F t).tsum_eq.symm

end Manin
