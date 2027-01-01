import Manin.EntropyStageSlice

/-! An independent later coordinate in the finite auxiliary sample of §30.
The product factorization below applies to the pair of retained data and the
original tail at a fixed stage. Identifying that pair with the manuscript's
recorded state and test residue is a separate application step. -/

namespace Manin

open Finset

variable {n T : ℕ} {Earlier Later : Type*} {B : Fin n → Type*}
  [Fintype Earlier] [Fintype Later] [∀ i, Fintype (B i)]

/-- A separately sampled later coordinate factors out of every fixed-stage
expectation of an observable on the retained data and original tail. This
requires normalization of the block weights to integrate out unused copies,
but no normalization or positivity of the later weight for the identity. -/
theorem entropy_auxiliary_later_independent
    (earlyWeight : Earlier → ℝ) (blockWeight : ∀ i, B i → ℝ)
    (laterWeight : Later → ℝ)
    (hblock : ∀ i, ∑ x, blockWeight i x = 1)
    (F : Earlier → EntropyTail B → ℝ) (G : Later → ℝ)
    (r : Fin T) :
    (∑ sr : EntropyAuxiliarySample Earlier B T × Later,
      if sr.1.stage = r then
        entropyAuxiliaryWeight earlyWeight blockWeight sr.1 *
          laterWeight sr.2 * F sr.1.earlier (sr.1.tails 0) * G sr.2
      else 0) =
      (∑ e : Earlier, ∑ tail : EntropyTail B,
        earlyWeight e * (∏ i, blockWeight i (tail i)) / T * F e tail) *
      (∑ z : Later, laterWeight z * G z) := by
  classical
  simp only [Fintype.sum_prod_type]
  calc
    (∑ s : EntropyAuxiliarySample Earlier B T, ∑ z : Later,
        if s.stage = r then
          entropyAuxiliaryWeight earlyWeight blockWeight s *
            laterWeight z * F s.earlier (s.tails 0) * G z
        else 0) =
        (∑ s : EntropyAuxiliarySample Earlier B T,
          if s.stage = r then
            entropyAuxiliaryWeight earlyWeight blockWeight s *
              F s.earlier (s.tails 0) else 0) *
          (∑ z : Later, laterWeight z * G z) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = _ := by rw [entropy_auxiliary_original_slice earlyWeight blockWeight hblock F r]

/-- If the later coordinate is normalized, forgetting it preserves the
fixed-stage joint law of the retained data and original tail. -/
theorem entropy_auxiliary_later_forget
    (earlyWeight : Earlier → ℝ) (blockWeight : ∀ i, B i → ℝ)
    (laterWeight : Later → ℝ)
    (hblock : ∀ i, ∑ x, blockWeight i x = 1)
    (hlater : ∑ z, laterWeight z = 1)
    (F : Earlier → EntropyTail B → ℝ) (r : Fin T) :
    (∑ sr : EntropyAuxiliarySample Earlier B T × Later,
      if sr.1.stage = r then
        entropyAuxiliaryWeight earlyWeight blockWeight sr.1 *
          laterWeight sr.2 * F sr.1.earlier (sr.1.tails 0)
      else 0) =
      ∑ e : Earlier, ∑ tail : EntropyTail B,
        earlyWeight e * (∏ i, blockWeight i (tail i)) / T * F e tail := by
  simpa [hlater] using
    entropy_auxiliary_later_independent earlyWeight blockWeight laterWeight
      hblock F (fun _ => 1) r

end Manin
