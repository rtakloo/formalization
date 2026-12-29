import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite

/-! §26, v1 lines 5796–5808. Count the regular valuation shells by
recording the distance of i from its lower endpoint and the scalar
valuation b. Here B denotes B' in the manuscript. This counts triples,
without asserting a Haar normalization or a local support criterion. -/
namespace QuadraticTwists.Hilbert.Hecke

variable (r A B : ℤ)

def ttShell :=
  {p : ℤ × ℤ × ℤ // 2*p.1 + p.2.1 = r+B ∧ 0 ≤ p.1 ∧ 0 ≤ p.1+p.2.1 ∧
    -p.1-p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ p.1+A-B}

def ttShellEquiv : ttShell r A B ≃ Set.Icc (0 : ℤ) (r+A) × Set.Icc (0 : ℤ) (r+B) where
  toFun := by
    rintro ⟨⟨b,j,i⟩,h⟩
    dsimp only at h
    exact (⟨i+b+j, by constructor <;> omega⟩, ⟨b, by constructor <;> omega⟩)
  invFun := by
    rintro ⟨⟨k,hk⟩,⟨b,hb⟩⟩
    rw [Set.mem_Icc] at hk hb
    refine ⟨(b,r+B-2*b,k+b-r-B), ?_⟩
    dsimp only
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  left_inv := by
    rintro ⟨⟨b,j,i⟩,h⟩
    dsimp only at h
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv := by
    rintro ⟨⟨k,hk⟩,⟨b,hb⟩⟩
    exact Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext rfl)

theorem tt_shell_card :
    Nat.card (ttShell r A B) = (r+A+1).toNat * (r+B+1).toNat := by
  rw [Nat.card_congr (ttShellEquiv r A B), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp

theorem tt_shell_count :
    (Nat.card (ttShell r A B) : ℤ) =
      if 0 ≤ r+A ∧ 0 ≤ r+B then (r+A+1)*(r+B+1) else 0 := by
  rw [tt_shell_card, Nat.cast_mul]
  split
  · rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  · by_cases h : r+A < 0
    · rw [Int.toNat_of_nonpos (by omega : r+A+1 ≤ 0), Nat.cast_zero, zero_mul]
    · rw [Int.toNat_of_nonpos (by omega : r+B+1 ≤ 0), Nat.cast_zero, mul_zero]

end QuadraticTwists.Hilbert.Hecke
