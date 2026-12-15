import QuadraticTwists.SmallProductMeans
import QuadraticTwists.SmallProductPolylog
import QuadraticTwists.VariableList

/-! # Theorem 20.3, fixed-size moving lists with small primitive products -/
noncomputable section
namespace QuadraticTwists.Arithmetic.VariableList
open Sieve Transfer TraceError Instance Finset Filter Topology Real Joint.Intervals Moments
open FixedList
open scoped Classical
variable {X : ℕ → Population} {n : ℕ} (U : Data X n)
variable (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (ho : OrderedAtOne) {C : ℝ} (hH : Exceptions.Ratio.Hadamard C)
    (hs : SmallProduct.Siegel) (T : Inputs X) (D : Ramanujan)
    (hw : Tendsto (FixedList.length X) atTop atTop) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    {A : ℝ} (hA : 0 < A)
include E H F ho hH hs T D hw hh hA

theorem small_products (hq : ∀ i l, i ≠ l → ∀ᶠ k in atTop,
    ((Exceptions.pairChar (U.D i k).χ (U.D l k).χ).conductor:ℝ) ≤
      (log (FixedList.length X k))^A) :
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (clipped T 1) (Hit U h)) atTop ∧
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (fun k => uniform (X k)) (Hit U h)) atTop := by
  refine finite_union U E H F ?_ T D hw h hh
  intro i l he j _ a ha ha'
  exact SmallProduct.mixed (U.pair i l he) (places j) (places_prime j) H F E ho hH hs D
    T.pos hA ha ha' hw (U.small i) (U.small l) (Eventually.of_forall (U.admissible i))
    (Eventually.of_forall (U.admissible l)) (hq i l he)

end QuadraticTwists.Arithmetic.VariableList
