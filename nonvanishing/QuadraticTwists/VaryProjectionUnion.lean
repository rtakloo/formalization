import QuadraticTwists.VariableListResult

/-! The individual polylogarithmic conductor specialization of Theorem 20.3
for a fixed finite number of moving twists. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.VariableList
open Sieve Sieve.SmallProduct Transfer TraceError Instance Finset Filter Topology Real FixedList
open scoped Classical

def of_polylog {X : ℕ → Population} {n : ℕ} (d : Fin n → ℕ → Twist)
    (hi : ∀ k, Function.Injective (fun i => (d i k).value))
    (ha : ∀ i k, sign (X k) (d i k) = 1)
    (v : ∀ i k, Continued (X k) (d i k))
    (hw : Tendsto (FixedList.length X) atTop atTop) {A : ℝ}
    (hd : ∀ i, ∀ᶠ k in atTop, ((d i k).q:ℝ) ≤ (log (FixedList.length X k))^A) :
    Data X n where
  D := d
  distinct := hi
  admissible := ha
  values := v
  small := fun i => polylog_subpower hw (fun k => by exact_mod_cast (d i k).positive) (hd i)

theorem individual_polylog {X : ℕ → Population} {n : ℕ} (d : Fin n → ℕ → Twist)
    (hi : ∀ k, Function.Injective (fun i => (d i k).value))
    (ha : ∀ i k, sign (X k) (d i k) = 1)
    (v : ∀ i k, Continued (X k) (d i k))
    (hw : Tendsto (FixedList.length X) atTop atTop) {A : ℝ} (hA : 0 < A)
    (hd : ∀ i, ∀ᶠ k in atTop, ((d i k).q:ℝ) ≤ (log (FixedList.length X k))^A)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (ho : OrderedAtOne) {C : ℝ} (hH : Exceptions.Ratio.Hadamard C)
    (hs : Siegel) (T : Inputs X) (D : Ramanujan)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    let U := of_polylog d hi ha v hw hd
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (clipped T 1) (Hit U h)) atTop ∧
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (fun k => uniform (X k)) (Hit U h)) atTop := by
  intro U
  refine small_products U E H F ho hH hs T D hw h hh (show 0 < 2*A by positivity) ?_
  intro i l he
  exact polylog_product (U.pair i l he) ∅ (by simp) (hd i) (hd l)

end QuadraticTwists.Arithmetic.VariableList
