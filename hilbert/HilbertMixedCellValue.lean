import HilbertMixedFiniteMain
import HilbertMixedMainDivision
import HilbertMixedRegularError

/-! §25. Common finite and real factors indexed by the rational orbit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Oscillation
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)) (n : InfinitePlace F → ℕ)
  {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)

def mixedCellValue (δ : Option F) : ℂ :=
  mixedCellProduct E τ L ν r δ *
    ∏ j, mixedArch (n j) (δ.map (fun x => arch IsTotallyReal.isReal x j))

theorem mixed_cell_value_regular (t : Fˣ) :
    mixedCellValue E τ L ν n r (some (t:F)) = mixedRawTerm E ν τ L n r t := by
  rw [mixedCellValue,mixed_cell_regular]
  rfl

theorem mixed_cell_value_special (hn : ∀ j, 3 ≤ n j) (he : ∀ j, Even (n j+1)) (weyl : Bool) :
    mixedCellValue E τ L ν n r (if weyl then some 0 else none) =
      mixedCellProduct E τ L ν r (if weyl then some 0 else none) * mixedRealCells n weyl := by
  unfold mixedCellValue mixedRealCells
  refine congrArg₂ (· * ·) rfl ?_
  apply Finset.prod_congr rfl
  intro j _
  rw [mixed_joint_integral (n j) (hn j) (he j) (if weyl then some 0 else none) (by cases weyl <;> simp)]
  cases weyl <;> simp [arch]

end QuadraticTwists.Hilbert.Hecke
