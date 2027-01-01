import Manin.EntropyAuxiliarySample

/-! Normalization of the finite independent-copy law in Proposition 30.2.
The raw coordinate weights may vanish. No conditioning on a positive support
or on a regularity event occurs here. -/

namespace Manin

open Finset

variable {n T : ℕ} {Earlier : Type*} {B : Fin n → Type*}

def entropyAuxiliaryCoordinates :
    EntropyAuxiliarySample Earlier B T ≃
      Earlier × ((Fin (T + 1) → EntropyTail B) × Fin T) where
  toFun s := (s.earlier, s.tails, s.stage)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := by intro s; cases s; rfl
  right_inv := by intro x; cases x with | mk e x => cases x; rfl

variable [Fintype Earlier] [∀ i, Fintype (B i)]

private theorem entropy_tail_weight_sum (blockWeight : ∀ i, B i → ℝ)
    (hblock : ∀ i, ∑ x, blockWeight i x = 1) :
    (∑ tail : EntropyTail B, ∏ i, blockWeight i (tail i)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hblock]

private theorem entropy_copy_weight_sum (blockWeight : ∀ i, B i → ℝ)
    (hblock : ∀ i, ∑ x, blockWeight i x = 1) :
    (∑ tails : Fin (T + 1) → EntropyTail B,
      ∏ j, ∏ i, blockWeight i (tails j i)) = 1 := by
  classical
  calc
    (∑ tails : Fin (T + 1) → EntropyTail B,
        ∏ j, ∏ i, blockWeight i (tails j i)) =
        ∏ j : Fin (T + 1),
          ∑ tail : EntropyTail B, ∏ i, blockWeight i (tail i) := by
      exact (Fintype.prod_sum
        (fun (_j : Fin (T + 1)) (tail : EntropyTail B) =>
          ∏ i, blockWeight i (tail i))).symm
    _ = 1 := by simp [entropy_tail_weight_sum blockWeight hblock]

private theorem entropy_stage_weight_sum (hT : 0 < T) :
    (∑ _r : Fin T, (1 : ℝ) / T) = 1 := by
  simp [hT.ne']

/-- The unconditioned auxiliary sample has total mass one whenever the
retained coordinate and each later block coordinate are normalized. -/
theorem entropy_auxiliary_weight_sum
    (earlyWeight : Earlier → ℝ) (blockWeight : ∀ i, B i → ℝ)
    (hT : 0 < T) (hearly : ∑ e, earlyWeight e = 1)
    (hblock : ∀ i, ∑ x, blockWeight i x = 1) :
    (∑ s : EntropyAuxiliarySample Earlier B T,
      entropyAuxiliaryWeight earlyWeight blockWeight s) = 1 := by
  classical
  rw [Fintype.sum_equiv entropyAuxiliaryCoordinates
    (fun s : EntropyAuxiliarySample Earlier B T =>
      entropyAuxiliaryWeight earlyWeight blockWeight s)
    (fun x : Earlier × ((Fin (T + 1) → EntropyTail B) × Fin T) =>
      earlyWeight x.1 * (∏ j, ∏ i, blockWeight i (x.2.1 j i)) / T)
    (by intro s; rfl)]
  simp only [Fintype.sum_prod_type]
  have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hstage (e : Earlier) (tails : Fin (T + 1) → EntropyTail B) :
      (∑ _r : Fin T,
        earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i)) / T) =
        earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_eq_mul_inv]
    calc
      (T : ℝ) * ((earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i))) *
        (T : ℝ)⁻¹) =
          (earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i))) *
            ((T : ℝ) * (T : ℝ)⁻¹) := by ring
      _ = _ := by simp [hTne]
  simp_rw [hstage]
  simp_rw [← Finset.mul_sum]
  simp [entropy_copy_weight_sum blockWeight hblock, hearly]

/-- Each fixed stage integer has the advertised marginal mass `1/T` in the
unconditioned auxiliary sample. -/
theorem entropy_auxiliary_stage_mass
    (earlyWeight : Earlier → ℝ) (blockWeight : ∀ i, B i → ℝ)
    (hT : 0 < T) (hearly : ∑ e, earlyWeight e = 1)
    (hblock : ∀ i, ∑ x, blockWeight i x = 1) (r : Fin T) :
    (∑ s : EntropyAuxiliarySample Earlier B T,
      if s.stage = r then entropyAuxiliaryWeight earlyWeight blockWeight s else 0) =
        (1 : ℝ) / T := by
  classical
  rw [Fintype.sum_equiv entropyAuxiliaryCoordinates
    (fun s : EntropyAuxiliarySample Earlier B T =>
      if s.stage = r then entropyAuxiliaryWeight earlyWeight blockWeight s else 0)
    (fun x : Earlier × ((Fin (T + 1) → EntropyTail B) × Fin T) =>
      if x.2.2 = r then
        earlyWeight x.1 * (∏ j, ∏ i, blockWeight i (x.2.1 j i)) / T else 0)
    (by intro s; rfl)]
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hcopy := entropy_copy_weight_sum (T := T) blockWeight hblock
  have htail (e : Earlier) :
      (∑ tails : Fin (T + 1) → EntropyTail B,
        earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i)) / T) =
        earlyWeight e / T := by
    calc
      (∑ tails : Fin (T + 1) → EntropyTail B,
          earlyWeight e * (∏ j, ∏ i, blockWeight i (tails j i)) / T) =
          ∑ tails : Fin (T + 1) → EntropyTail B,
            (earlyWeight e / T) * (∏ j, ∏ i, blockWeight i (tails j i)) := by
        apply Finset.sum_congr rfl
        intro tails _
        ring
      _ = (earlyWeight e / T) *
            (∑ tails : Fin (T + 1) → EntropyTail B,
              ∏ j, ∏ i, blockWeight i (tails j i)) := by rw [Finset.mul_sum]
      _ = earlyWeight e / T := by rw [hcopy]; ring
  simp_rw [htail]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hearly]

end Manin
