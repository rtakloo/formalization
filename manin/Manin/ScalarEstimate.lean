import Manin.ScalarComplement
import Manin.OpenCounts

/-! Lemmas 3.2 and 6.2. A projective count and a deletion bound give
the point estimate on the actual complementary open subscheme. -/
namespace Manin
open AlgebraicGeometry CategoryTheory

universe u
variable {O k : Type u} [CommRing O] [Field k] {Y U Z : Scheme.{u}}

theorem scalar_open_estimate (p : Y ⟶ Spec (.of O)) (f : O →+* k)
    [Finite (ScalarPoint p f)] (j : U ⟶ Y) [IsOpenImmersion j]
    (i : Z ⟶ Y) [IsClosedImmersion i] (h : Set.range j.base = (Set.range i.base)ᶜ)
    {q A B C : ℝ} {d : ℕ} (hq : 2 ≤ q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hY : |(Nat.card (ScalarPoint p f) : ℝ) - projectivePoints q d| ≤
      B * q ^ d * Real.sqrt q⁻¹ + C * (q ^ d / q))
    (hZ : (Nat.card (ScalarPoint (i ≫ p) f) : ℝ) ≤ A * (projectivePoints q d - q ^ d)) :
    |(Nat.card (ScalarPoint (j ≫ p) f) : ℝ) - q ^ d| ≤
      (B + 2 * C + 2 * A + 2) * q ^ d * Real.sqrt q⁻¹ := by
  have he := abs_open_count_error hq hA hC hY (Nat.cast_nonneg _) hZ
  rwa [← scalar_complement_card p f j i h,Nat.cast_add,add_sub_cancel_right] at he

end Manin
