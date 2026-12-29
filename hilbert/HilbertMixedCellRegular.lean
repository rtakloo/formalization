import HilbertMixedCellProduct
import HilbertMixedSignedFinite

/-! §25. Recover the actual signed regular factors from the common
finite test for every nonzero rational orbit parameter. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)

theorem mixed_test_regular (w : P) (hw : w ∉ E) (t : Fˣ) (p : fieldAt w × fieldAt w) :
    mixedTestAt E τ L r w (some (FinitePlace.embedding w.maximalIdeal (t:F))) p =
      mixedRegularGood w (τ w) (FinitePlace.embedding w.maximalIdeal (t:F)) (mixedPower r w) p := by
  rw [mixed_test_at_good E τ L r w hw,finiteTest,if_neg hw,mixedRegularGood,mixedPower]
  split <;> rfl

theorem mixed_cell_regular (t : Fˣ) :
    mixedCellProduct E τ L ν r (some (t:F)) = mixedSignedFinite E ν τ L r t := by
  unfold mixedCellProduct mixedSignedFinite mixedSignedBad mixedSignedGood
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro w _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p =>
      mixed_test_at_bad E τ L r w.val w.property (some (FinitePlace.embedding w.val.maximalIdeal (t:F))) p
  apply finprod_congr
  intro w
  by_cases hw : w ∈ E
  · simp [hw]
  rw [if_neg hw,if_neg hw]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (mixed_test_regular E τ L r w hw t)

end QuadraticTwists.Hilbert.Hecke
