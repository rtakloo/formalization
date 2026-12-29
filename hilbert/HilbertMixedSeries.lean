import HilbertMixedIndex
import HilbertDiagonalPGL

/-! §25. Reindex the convergent diagonal series, then sum the rational
translations within each T–N cell before summing over cells. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def mixedDiagonal : (Option F × (Fˣ × F)) ≃ (diagonalPGL F).range :=
  mixedIndexEquiv.trans (diagonalEquiv F)

theorem mixed_diagonal_series (f : (diagonalPGL F).range → ℂ) (c : ℂ)
    (h : HasSum f c) :
    HasSum (fun p => f (mixedDiagonal p)) c ∧
    HasSum (fun a : Option F => ∑' z : Fˣ, ∑' b : F, f (mixedDiagonal (a,z,b))) c := by
  have hs : HasSum (fun p => f (mixedDiagonal p)) c := mixedDiagonal.hasSum_iff.mpr h
  refine ⟨hs, hs.prod_fiberwise ?_⟩
  intro a
  have ha : Summable (fun p : Fˣ × F => f (mixedDiagonal (a,p))) :=
    hs.summable.comp_injective (show Function.Injective (fun p : Fˣ × F => (a,p)) from fun _ _ e => congrArg Prod.snd e)
  rw [← ha.tsum_prod]
  exact ha.hasSum

end QuadraticTwists.Hilbert.Hecke
