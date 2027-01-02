import Manin.UnitaryWholePole
import Manin.UnitaryWholeTranslate

/-! Provisional A161. arXiv:2612.37749v1, §28, lines 6535–6549 and 6670–6693.
Remove one slot and fix all other draws. The class list, lines and exceptional
integers depend on the residual record alone. Each class uses the entire
conditional prime and coset law. -/

namespace Manin

open Finset Real
open scoped Classical

variable {W Z I X : Type}

/-- The original law factors on every test of the residual record and removed draw. -/
def UnitaryWholePoleFactorization (joint : UnitaryWholeTranslateLaw W)
    (residual : UnitaryWholeTranslateLaw Z) (slot : Z → UnitaryWholeTranslateLaw (ℕ × X))
    (split : W → Z × (ℕ × X)) : Prop :=
  ∀ f : Z → ℕ × X → ℝ,
    (∑ w ∈ joint.records, joint.weight w * f (split w).1 (split w).2) =
      ∑ z ∈ residual.records, residual.weight z *
        ∑ y ∈ (slot z).records, (slot z).weight y * f z y

/-- The class data use the full slot law, including draws outside the witness event. -/
def UnitaryWholePoleSameLaw (slot : UnitaryWholeTranslateLaw (ℕ × X))
    (S : UnitaryWholePoleSlot X) : Prop :=
  ∀ f : ℕ × X → ℝ,
    (∑ y ∈ slot.records, slot.weight y * f y) =
      ∑ p ∈ S.primes, S.weight p * ∑ x ∈ S.cosets p, S.contact p x * f (p, x)

/-- A record is counted once if any class fixed at its residual data witnesses the pole. -/
def unitaryWholePoleFiberEvent (split : W → Z × (ℕ × X)) (J : Z → Finset I)
    (S : Z → I → UnitaryWholePoleSlot X) (w : W) : Prop :=
  ∃ i ∈ J (split w).1, (S (split w).1 i).witness (split w).2.1 (split w).2.2

/-- At fixed residual data, use the union bound before applying the class sum. -/
theorem unitary_whole_pole_fiber_classes (slot : UnitaryWholeTranslateLaw (ℕ × X))
    (J : Finset I) (S : I → UnitaryWholePoleSlot X)
    (hlaw : ∀ i ∈ J, UnitaryWholePoleSameLaw slot (S i)) :
    unitaryWholeTranslateMass slot (fun y ↦ ∃ i ∈ J, (S i).witness y.1 y.2) ≤
      ∑ i ∈ J, unitaryWholePoleMass (S i) := by
  let hit := fun i (y : ℕ × X) ↦ (S i).witness y.1 y.2
  calc
    _ ≤ ∑ i ∈ J, unitaryWholeTranslateMass slot (hit i) := by
      unfold unitaryWholeTranslateMass
      rw [sum_comm (s := J)]
      refine sum_le_sum fun y hy ↦ ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (slot.nonneg y hy)
      have hn (i) (_ : i ∈ J) : 0 ≤ (if hit i y then (1 : ℝ) else 0) := by
        split <;> simp
      split
      · rename_i he
        obtain ⟨i, hi, hw⟩ := he
        have hle := single_le_sum hn hi
        rw [if_pos (show hit i y from hw)] at hle
        exact hle
      · exact sum_nonneg hn
    _ = _ := by
      refine sum_congr rfl fun i hi ↦ ?_
      unfold unitaryWholeTranslateMass unitaryWholePoleMass
      rw [hlaw i hi (fun y ↦ if hit i y then 1 else 0)]
      simp only [hit, sum_filter, mul_ite, mul_one, mul_zero]

/-- Average the uniform class estimate over the original residual law. The
scale is fixed for the removed slot and the class count is bounded at each
residual record, including when the list is empty. -/
theorem unitary_whole_pole_fiber (joint : UnitaryWholeTranslateLaw W)
    (residual : UnitaryWholeTranslateLaw Z) (slot : Z → UnitaryWholeTranslateLaw (ℕ × X))
    (split : W → Z × (ℕ × X)) (J : Z → Finset I) (S : Z → I → UnitaryWholePoleSlot X)
    {B R Rstar C K A : ℝ} (hstar : 2 ≤ Rstar) (hscale : Rstar ≤ R)
    (hB : log B ≤ Rstar ^ (1 / 8 : ℝ)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hprod : UnitaryWholePoleFactorization joint residual slot split)
    (hcard : ∀ z ∈ residual.records, ((J z).card : ℝ) ≤ A)
    (hlaw : ∀ z ∈ residual.records, ∀ i ∈ J z, UnitaryWholePoleSameLaw (slot z) (S z i))
    (hslot : ∀ z ∈ residual.records, ∀ i ∈ J z,
      UnitaryWholePoleInputs (S z i) B R (R ^ (-(7 : ℝ) / 8)) C K) :
    unitaryWholeTranslateMass joint (unitaryWholePoleFiberEvent split J S) ≤
      A * (C / log 2 + 2 * K) * Rstar ^ (-(3 : ℝ) / 4) := by
  let event := fun z (y : ℕ × X) ↦ ∃ i ∈ J z, (S z i).witness y.1 y.2
  have hmass : unitaryWholeTranslateMass joint (unitaryWholePoleFiberEvent split J S) =
      ∑ z ∈ residual.records, residual.weight z * unitaryWholeTranslateMass (slot z) (event z) :=
    hprod (fun z y ↦ @ite ℝ (event z y) (Classical.propDecidable _) 1 0)
  rw [hmass]
  calc
    _ ≤ ∑ z ∈ residual.records, residual.weight z *
        (A * (C / log 2 + 2 * K) * Rstar ^ (-(3 : ℝ) / 4)) := by
      refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left ?_ (residual.nonneg z hz)
      exact (unitary_whole_pole_fiber_classes (slot z) (J z) (S z) (hlaw z hz)).trans
        (unitary_whole_pole_classes (J z) (S z) (fun _ ↦ R) hstar hB hC hK (hcard z hz)
          (fun _ _ ↦ hscale) (hslot z hz))
    _ = _ := by rw [← sum_mul, residual.total, one_mul]

end Manin
