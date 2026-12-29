import HilbertMixedSquare
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! §25. The active and exceptional sets are disjoint, and together
contain every nonunit finite place of the rational parameter. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem mixed_active_formula (E : Finset (FinitePlace F)) (r : Places S K → ℕ) (t : Fˣ) :
    (∏ w ∈ mixedActive E r t, w (t:F)) * (∏ w ∈ E, w (t:F)) *
      |(Algebra.norm ℚ (t:F):ℝ)| = 1 := by
  have hd : Disjoint (mixedActive E r t) E :=
    disjoint_left.mpr fun _ hw => (mem_sdiff.mp hw).2
  have hs : Function.mulSupport (fun w : FinitePlace F => w (t:F)) ⊆
      (↑(mixedActive E r t ∪ E) : Set (FinitePlace F)) := by
    intro w hw
    by_cases h : w ∈ E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_union_right _ ((FinitePlace.mulSupport_finite t.ne_zero).mem_toFinset.mpr hw),h⟩)
  have he := FinitePlace.prod_eq_inv_abs_norm t.ne_zero
  rw [finprod_eq_prod_of_mulSupport_subset _ hs,prod_union hd] at he
  have hn : Algebra.norm ℚ (t:F) ≠ 0 := (t.isUnit.map (Algebra.norm ℚ)).ne_zero
  rw [he,Rat.cast_inv,Rat.cast_abs,inv_mul_cancel₀ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hn))]

end QuadraticTwists.Hilbert.Hecke
