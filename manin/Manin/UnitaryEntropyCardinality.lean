import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Provisional A138. §30, v1 lines 6932–6946, 7053–7070 and 7101–7102.
Here `N` is the dimension of the faithful matrix realization and `f` is the depth. -/

namespace Manin

variable {A : Type} [Fintype A] {q f N : ℕ}

/-- An injective matrix realization bounds the residue alphabet by the number of matrices. -/
theorem unitary_entropy_card (hq : 0 < q)
    (ρ : A → Matrix (Fin N) (Fin N) (ZMod (q ^ f))) (hρ : Function.Injective ρ) :
    Fintype.card A ≤ q ^ (f * N ^ 2) := by
  have : NeZero (q ^ f) := ⟨(pow_pos hq f).ne'⟩
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective ρ hρ).trans_eq ?_
  change Nat.card (Fin N → Fin N → ZMod (q ^ f)) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← pow_mul (q ^ f), ← pow_mul q, sq]

/-- The residue alphabet satisfies the logarithmic bound for the entropy union on `[Q, 2Q)`. -/
theorem unitary_entropy_log_card [Nonempty A] {Q : ℝ} (hQ : 1 ≤ Q)
    (hlo : Q ≤ (q : ℝ)) (hhi : (q : ℝ) < 2 * Q)
    (ρ : A → Matrix (Fin N) (Fin N) (ZMod (q ^ f))) (hρ : Function.Injective ρ) :
    Real.log (2 * (Fintype.card A : ℝ)) ≤ (1 + (f : ℝ) * (N : ℝ) ^ 2) * Real.log (2 * Q) := by
  have hq : 0 < q := Nat.cast_pos.mp ((zero_lt_one.trans_le hQ).trans_le hlo)
  have hcard : (Fintype.card A : ℝ) ≤ (q : ℝ) ^ (f * N ^ 2) := by
    rw [← Nat.cast_pow, Nat.cast_le]
    exact unitary_entropy_card hq ρ hρ
  calc
    _ ≤ Real.log ((2 * Q) ^ (1 + f * N ^ 2)) := by
      apply Real.log_le_log (mul_pos zero_lt_two (Nat.cast_pos.mpr Fintype.card_pos))
      rw [pow_add, pow_one]
      exact mul_le_mul (le_mul_of_one_le_right zero_le_two hQ)
        (hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg q) hhi.le _))
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]

end Manin
