import HilbertMixedTestMatch
import HilbertMixedPrimeSet

/-! §25. One product of local mixed tests for all rational indices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)

def mixedCellProduct (δ : Option F) : ℂ :=
  (∏ w : E, ∫ p, mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal)) p
    ∂mixedMeasure w.val (L w.val w.property)) *
  (∏ᶠ w, if w ∈ E then 1 else
    ∫ p, mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal)) p
      ∂(ν w).prod (localHaar w.maximalIdeal))

set_option maxHeartbeats 240000 in
theorem mixed_cell_special (weyl : Bool) :
    mixedCellProduct E τ L ν r (if weyl then some 0 else none) =
      mixedExceptional E τ L weyl *
        ∏ᶠ w, mixedGoodFactor E (originalTests E τ L) ν τ r weyl w := by
  have hδ (w : FinitePlace F) :
      (if weyl then some (0:F) else none).map (FinitePlace.embedding w.maximalIdeal) =
      (if weyl then some (0:fieldAt w) else none) := by
    cases weyl
    · rfl
    · exact congrArg some (map_zero (FinitePlace.embedding w.maximalIdeal))
  unfold mixedCellProduct mixedExceptional
  refine congrArg₂ (· * ·) ?_ ?_
  · apply Finset.prod_congr rfl
    intro w _
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hδ w.val,mixed_test_at_bad E τ L r w.val w.property]
    cases weyl <;> rfl
  · apply finprod_congr
    intro w
    unfold mixedGoodFactor
    by_cases hw : w ∈ E
    · simp only [if_pos hw]
    rw [if_neg hw,if_neg hw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hδ w,mixed_test_at_good E τ L r w hw]

end QuadraticTwists.Hilbert.Hecke
