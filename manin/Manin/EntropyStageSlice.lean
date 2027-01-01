import Manin.EntropyAuxiliaryNormalization

/-! Fixed-stage slicing of the finite auxiliary-copy law in Proposition 30.2.
The observable may depend on all retained coordinates and all raw later
copies, but not on the independent uniform stage integer. This is the
algebraic slice identity before any comparison of records. -/

namespace Manin

open Finset

variable {n T : ℕ} {Earlier : Type*} {B : Fin n → Type*}
  [Fintype Earlier] [∀ i, Fintype (B i)]

/-- A fixed stage has one `1/T` share of the raw product expectation of
any stage-independent observable. This does not require positive weights;
the probability interpretation additionally requires nonnegativity and
normalization of all coordinate weights. -/
theorem entropy_auxiliary_stage_slice
    (earlyWeight : Earlier → ℝ) (blockWeight : ∀ i, B i → ℝ)
    (F : Earlier → (Fin (T + 1) → EntropyTail B) → ℝ) (r : Fin T) :
    (∑ s : EntropyAuxiliarySample Earlier B T,
      if s.stage = r then
        entropyAuxiliaryWeight earlyWeight blockWeight s * F s.earlier s.tails else 0) =
      ∑ e : Earlier, ∑ tails : Fin (T + 1) → EntropyTail B,
        earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i)) / T * F e tails := by
  classical
  rw [Fintype.sum_equiv entropyAuxiliaryCoordinates
    (fun s : EntropyAuxiliarySample Earlier B T =>
      if s.stage = r then
        entropyAuxiliaryWeight earlyWeight blockWeight s * F s.earlier s.tails else 0)
    (fun x : Earlier × ((Fin (T + 1) → EntropyTail B) × Fin T) =>
      if x.2.2 = r then
        earlyWeight x.1 * (∏ j, ∏ i, blockWeight i (x.2.1 j i)) / T * F x.1 x.2.1
      else 0)
    (by intro s; rfl)]
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem entropy_copy_original_sum (w : EntropyTail B → ℝ)
    (hw : ∑ v, w v = 1) (f : EntropyTail B → ℝ) :
    (∑ tails : Fin (T + 1) → EntropyTail B,
      (∏ j, w (tails j)) * f (tails 0)) =
      ∑ v, w v * f v := by
  classical
  let E : (Fin (T + 1) → EntropyTail B) ≃
      EntropyTail B × (Fin T → EntropyTail B) :=
    (Fin.consEquiv (fun _ : Fin (T + 1) => EntropyTail B)).symm
  rw [Fintype.sum_equiv E
    (fun tails : Fin (T + 1) → EntropyTail B =>
      (∏ j, w (tails j)) * f (tails 0))
    (fun x : EntropyTail B × (Fin T → EntropyTail B) =>
      (w x.1 * ∏ j, w (x.2 j)) * f x.1)
    (by intro tails; simp [E, Fin.prod_univ_succ, Fin.tail])]
  simp only [Fintype.sum_prod_type]
  have hrest : (∑ rest : Fin T → EntropyTail B, ∏ j, w (rest j)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hw]
  calc
    (∑ v, ∑ rest : Fin T → EntropyTail B,
        (w v * ∏ j, w (rest j)) * f v) =
        ∑ v, (w v * f v) * (∑ rest : Fin T → EntropyTail B,
          ∏ j, w (rest j)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro rest _
      ring
    _ = ∑ v, w v * f v := by rw [hrest]; simp

/-- After fixing the stage, summing out unused copies leaves the original
tail law. The statement does not identify the actual recursively generated
manuscript sample with this finite product model. -/
theorem entropy_auxiliary_original_slice
    (earlyWeight : Earlier → ℝ) (blockWeight : ∀ i, B i → ℝ)
    (hblock : ∀ i, ∑ x, blockWeight i x = 1)
    (F : Earlier → EntropyTail B → ℝ) (r : Fin T) :
    (∑ s : EntropyAuxiliarySample Earlier B T,
      if s.stage = r then
        entropyAuxiliaryWeight earlyWeight blockWeight s *
          F s.earlier (s.tails 0) else 0) =
      ∑ e : Earlier, ∑ tail : EntropyTail B,
        earlyWeight e * (∏ i, blockWeight i (tail i)) / T * F e tail := by
  classical
  rw [entropy_auxiliary_stage_slice earlyWeight blockWeight
    (fun e tails => F e (tails 0)) r]
  have htail :
      (∑ tail : EntropyTail B, ∏ i, blockWeight i (tail i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hblock]
  apply Finset.sum_congr rfl
  intro e _
  calc
    (∑ tails : Fin (T + 1) → EntropyTail B,
        earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i)) / T *
          F e (tails 0)) =
        (earlyWeight e / T) *
          (∑ tails : Fin (T + 1) → EntropyTail B,
            (∏ j, ∏ i, blockWeight i (tails j i)) * F e (tails 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tails _
      ring
    _ = (earlyWeight e / T) *
          (∑ tail : EntropyTail B,
            (∏ i, blockWeight i (tail i)) * F e tail) := by
      rw [entropy_copy_original_sum (T := T)
        (fun tail : EntropyTail B => ∏ i, blockWeight i (tail i)) htail]
    _ = ∑ tail : EntropyTail B,
          earlyWeight e * (∏ i, blockWeight i (tail i)) / T * F e tail := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tail _
      ring

end Manin
