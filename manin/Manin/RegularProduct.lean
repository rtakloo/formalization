import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Lemma 3.3, Step 2. Operator norm convergence of ordered regularizing
products. The summability estimate for the local factors is an input. -/

namespace Manin

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The lowest index is the outermost map. No commutation is required. -/
noncomputable def regularProduct (A : ℕ → (E →L[ℂ] E)) : ℕ → (E →L[ℂ] E)
  | 0 => ContinuousLinearMap.id ℂ E
  | n + 1 => (regularProduct A n).comp (A n)

variable {A : ℕ → (E →L[ℂ] E)}

theorem norm_regularProduct_le
    (hA : Summable (fun n => ‖A n - ContinuousLinearMap.id ℂ E‖)) (n : ℕ) :
    ‖regularProduct A n‖ ≤ Real.exp (∑' k, ‖A k - ContinuousLinearMap.id ℂ E‖) := by
  let I := ContinuousLinearMap.id ℂ E
  have hb (k : ℕ) : ‖A k‖ ≤ Real.exp ‖A k - I‖ := by
    calc
      _ = ‖(A k - I) + I‖ := by rw [sub_add_cancel]
      _ ≤ ‖A k - I‖ + ‖I‖ := norm_add_le _ _
      _ ≤ ‖A k - I‖ + 1 := add_le_add_left (show ‖I‖ ≤ 1 from ContinuousLinearMap.norm_id_le) _
      _ ≤ _ := Real.add_one_le_exp _
  have h (m : ℕ) : ‖regularProduct A m‖ ≤ Real.exp (∑ k ∈ Finset.range m, ‖A k - I‖) := by
    induction m with
    | zero =>
      rw [regularProduct, Finset.range_zero, Finset.sum_empty, Real.exp_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ m hm =>
      rw [regularProduct, Finset.sum_range_succ, Real.exp_add]
      exact ((regularProduct A m).opNorm_comp_le _).trans
        (mul_le_mul hm (hb m) (norm_nonneg _) (Real.exp_pos _).le)
  exact (h n).trans (Real.exp_le_exp.mpr (hA.sum_le_tsum _ fun _ _ => norm_nonneg _))

/-- The increments are dominated by a constant times the local errors. -/
theorem tendsto_regularProduct [CompleteSpace E]
    (hA : Summable (fun n => ‖A n - ContinuousLinearMap.id ℂ E‖)) :
    ∃ T : E →L[ℂ] E, Tendsto (regularProduct A) atTop (𝓝 T) ∧
      ‖T‖ ≤ Real.exp (∑' k, ‖A k - ContinuousLinearMap.id ℂ E‖) := by
  let C := Real.exp (∑' k, ‖A k - ContinuousLinearMap.id ℂ E‖)
  have hc : CauchySeq (regularProduct A) := by
    refine cauchySeq_of_dist_le_of_summable _ ?_ (hA.mul_left C)
    intro n
    have he : regularProduct A (n+1) - regularProduct A n =
        (regularProduct A n).comp (A n - ContinuousLinearMap.id ℂ E) := by
      rw [regularProduct, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
    rw [dist_comm, dist_eq_norm, he]
    exact ((regularProduct A n).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (norm_regularProduct_le hA n) (norm_nonneg _))
  obtain ⟨T, ht⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨T, ht, le_of_tendsto ht.norm (Eventually.of_forall (norm_regularProduct_le hA))⟩

end Manin
