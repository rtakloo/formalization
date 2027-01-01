import Mathlib

/-! The finite product sample underlying the auxiliary-list relabeling in
Proposition 30.2. Coordinate zero is the original later tail. Coordinates
`Fin.succ a` are independent copies of the same tail, one for each list
at the active stage. The independent uniform stage integer is retained. -/

namespace Manin

open Finset

abbrev EntropyTail {n : ℕ} (B : Fin n → Type*) := ∀ i, B i

structure EntropyAuxiliarySample {n : ℕ} (Earlier : Type*)
    (B : Fin n → Type*) (T : ℕ) where
  earlier : Earlier
  tails : Fin (T + 1) → EntropyTail B
  stage : Fin T

noncomputable instance {n T : ℕ} {Earlier : Type*} {B : Fin n → Type*}
    [Fintype Earlier] [∀ i, Fintype (B i)] :
    Fintype (EntropyAuxiliarySample Earlier B T) := by
  letI : Finite (EntropyAuxiliarySample Earlier B T) :=
    Finite.of_injective
      (fun x : EntropyAuxiliarySample Earlier B T => (x.earlier, x.tails, x.stage))
      (by intro x y h; cases x; cases y; cases h; rfl)
  exact Fintype.ofFinite _

variable {n T : ℕ} {Earlier : Type*} {B : Fin n → Type*}

/-- Exchange the original tail with copy `a` while retaining the earlier
coordinates, the stage integer, and all other copies. -/
noncomputable def entropyAuxiliarySwap (a : Fin T) :
    EntropyAuxiliarySample Earlier B T ≃ EntropyAuxiliarySample Earlier B T where
  toFun s := ⟨s.earlier,
    fun j => s.tails (Equiv.swap (0 : Fin (T + 1)) (Fin.succ a) j), s.stage⟩
  invFun s := ⟨s.earlier,
    fun j => s.tails (Equiv.swap (0 : Fin (T + 1)) (Fin.succ a) j), s.stage⟩
  left_inv := by
    intro s
    cases s with
    | mk e v r =>
      change (⟨e, (fun j => v (Equiv.swap 0 (Fin.succ a)
        (Equiv.swap 0 (Fin.succ a) j))), r⟩ :
        EntropyAuxiliarySample Earlier B T) = ⟨e, v, r⟩
      simp only [Equiv.swap_apply_self]
  right_inv := by
    intro s
    cases s with
    | mk e v r =>
      change (⟨e, (fun j => v (Equiv.swap 0 (Fin.succ a)
        (Equiv.swap 0 (Fin.succ a) j))), r⟩ :
        EntropyAuxiliarySample Earlier B T) = ⟨e, v, r⟩
      simp only [Equiv.swap_apply_self]

@[simp]
theorem entropy_auxiliary_swap_earlier (a : Fin T)
    (s : EntropyAuxiliarySample Earlier B T) :
    (entropyAuxiliarySwap a s).earlier = s.earlier := rfl

@[simp]
theorem entropy_auxiliary_swap_stage (a : Fin T)
    (s : EntropyAuxiliarySample Earlier B T) :
    (entropyAuxiliarySwap a s).stage = s.stage := rfl

@[simp]
theorem entropy_auxiliary_swap_original (a : Fin T)
    (s : EntropyAuxiliarySample Earlier B T) :
    (entropyAuxiliarySwap a s).tails 0 = s.tails (Fin.succ a) := by
  simp [entropyAuxiliarySwap]

@[simp]
theorem entropy_auxiliary_swap_copy (a : Fin T)
    (s : EntropyAuxiliarySample Earlier B T) :
    (entropyAuxiliarySwap a s).tails (Fin.succ a) = s.tails 0 := by
  simp [entropyAuxiliarySwap]

/-- Product law: all later block coordinates have the same distribution
in the original tail and in each auxiliary copy. The stage integer has
uniform mass `1/T` independent of these coordinates. -/
noncomputable def entropyAuxiliaryWeight (earlyWeight : Earlier → ℝ)
    (blockWeight : ∀ i, B i → ℝ)
    (s : EntropyAuxiliarySample Earlier B T) : ℝ :=
  earlyWeight s.earlier *
    (∏ j : Fin (T + 1), ∏ i : Fin n, blockWeight i (s.tails j i)) /
    (T : ℝ)

theorem entropy_auxiliary_swap_weight (a : Fin T)
    (earlyWeight : Earlier → ℝ) (blockWeight : ∀ i, B i → ℝ)
    (s : EntropyAuxiliarySample Earlier B T) :
    entropyAuxiliaryWeight earlyWeight blockWeight (entropyAuxiliarySwap a s) =
      entropyAuxiliaryWeight earlyWeight blockWeight s := by
  unfold entropyAuxiliaryWeight entropyAuxiliarySwap
  change earlyWeight s.earlier *
      (∏ j : Fin (T + 1), ∏ i : Fin n,
        blockWeight i (s.tails (Equiv.swap 0 (Fin.succ a) j) i)) / (T : ℝ) =
    earlyWeight s.earlier *
      (∏ j : Fin (T + 1), ∏ i : Fin n, blockWeight i (s.tails j i)) / (T : ℝ)
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin (T + 1)) (Fin.succ a))
    (fun j => ∏ i : Fin n, blockWeight i (s.tails j i))]

/-- Lists earlier than `a` remain fixed when the actual tail is exchanged
with list `a`. -/
theorem entropy_auxiliary_swap_prefix (a j : Fin T) (hj : j < a)
    (s : EntropyAuxiliarySample Earlier B T) :
    (entropyAuxiliarySwap a s).tails (Fin.succ j) = s.tails (Fin.succ j) := by
  have h0 : Fin.succ j ≠ (0 : Fin (T + 1)) := by simp
  have ha : Fin.succ j ≠ Fin.succ a := by
    intro h
    exact (ne_of_lt hj) (Fin.succ_injective T h)
  simpa only [entropyAuxiliarySwap, Equiv.coe_fn_mk] using
    congrArg s.tails (Equiv.swap_apply_of_ne_of_ne h0 ha)

end Manin
