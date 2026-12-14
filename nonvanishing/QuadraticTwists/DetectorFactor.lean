import QuadraticTwists.DetectorWindow

/-! # Exact factorization of the rectangular sums in (14.2) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Finset

/-- A full rectangular window separates into the moments of orders
zero through two. No disjointness of the two prime sets is required. -/
theorem rectSum_eq (X : ℝ) (D E : Twist) (S T : Finset ℕ) :
    rectSum X D E S T =
      wm X D E S 2 * wm X D E T 0 + wm X D E S 0 * wm X D E T 2 +
      wm X D E S 0 * wm X D E T 0 + 2 * (wm X D E S 1 * wm X D E T 1) -
      2 * (wm X D E S 1 * wm X D E T 0) - 2 * (wm X D E S 0 * wm X D E T 1) := by
  simp only [rectSum,wm,Finset.sum_mul]
  simp only [Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring

/-- In the separated region the squared coefficient depends on the
left variable only. -/
theorem rectLeft_eq (X : ℝ) (D E : Twist) (S T : Finset ℕ) :
    rectLeft X D E S T = wm X D E S 2 * wm X D E T 0 := by
  simp only [rectLeft,wm,Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring

end QuadraticTwists.Arithmetic.Joint
