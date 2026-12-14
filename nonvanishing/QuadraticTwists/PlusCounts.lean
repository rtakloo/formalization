import QuadraticTwists.PlusAction

/-! # Counting the normalized eigenlines with both coefficients nonzero -/
noncomputable section
namespace QuadraticTwists.Arithmetic.PlusSpace.System
open Finset Sieve Transfer TraceError
open scoped Classical

variable (S : System) (R : Pair)
def success (v : S.lines) := v.val.val R.D₁.q * v.val.val R.D₂.q ≠ 0
abbrev allGood := {v : S.lines // S.success R v}
abbrev cuspGood := {v : S.cusp // S.success R v.val}

variable {S R} (B : S.Data R) (D : Ramanujan)

include B D in
theorem totals : Nat.card S.cusp = R.F.d ∧ R.F.d ≤ Nat.card S.lines ∧
    Nat.card S.lines ≤ R.F.d + 1 ∧ Nat.card (S.cuspGood R) ≤ Nat.card (S.allGood R) := by
  letI := finiteLines B D
  have h : Nat.card S.cusp = R.F.d := by
    rw [← Nat.card_congr B.corr,Nat.card_eq_fintype_card,Fintype.card_fin]
  refine ⟨h,?_,?_,?_⟩
  · rw [← h]
    exact Nat.card_le_card_of_injective (fun v : S.cusp => v.val) Subtype.val_injective
  · rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective _ (encode_injective B D)
  · let f : S.cuspGood R → S.allGood R := fun v => ⟨v.val.val,v.property⟩
    apply Nat.card_le_card_of_injective f
    intro v w h
    exact Subtype.ext (Subtype.ext (congrArg (fun a : S.allGood R => a.val) h))

include B in
theorem cusp_success (H : FirstMoment.External) :
    Nat.card (S.cuspGood R) = R.simultaneous.card := by
  letI : Fintype S.cusp := Fintype.ofEquiv _ B.corr
  have h := Plus.cusp_card B.corr (central (Joint.first R)) (central (Joint.second R))
    (fun v => v.val.val.val R.D₁.q) (fun v => v.val.val.val R.D₂.q) B.kz₁ B.kz₂
  have he : Nat.card (S.cuspGood R) = (univ.filter (fun v : S.cusp => S.success R v.val)).card := by
    unfold cuspGood
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have he' (i : Fin R.F.d) : central (Joint.first R) i * central (Joint.second R) i ≠ 0 ↔
      R.X.central i * R.Y.central i ≠ 0 := by
    rw [← Complex.ofReal_ne_zero,Complex.ofReal_mul,
      FirstMoment.center_real H (Joint.first R) R.admissible₁,
      FirstMoment.center_real H (Joint.second R) R.admissible₂]
    rfl
  refine he.trans (Eq.trans ?_ (h.symm.trans ?_))
  · exact congrArg Finset.card (filter_congr fun i _ => Iff.rfl)
  exact congrArg Finset.card (filter_congr fun i _ => he' i)

end QuadraticTwists.Arithmetic.PlusSpace.System
