import Manin.SplitDensity
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! §6. For the trivial splitting field the sum over all rational primes
diverges by Mathlib. Otherwise one can use the fixed-field count. -/
namespace Manin
open Filter Topology
open scoped Classical

def NilPrimeSet (Q : Set ℕ) : Prop :=
  Q = {p | Nat.Prime p} ∨ ∃ δ : ℝ, 0 < δ ∧
    Tendsto (fun n : ℕ => (((Finset.Ioc 0 n).filter (· ∈ Q)).card : ℝ) *
      Real.log n / n) atTop (𝓝 δ)

theorem nil_reciprocals_of_prime_set {Q : Set ℕ} (h : NilPrimeSet Q) :
    ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹) := by
  rcases h with rfl | ⟨δ,hδ,hd⟩
  · simpa only [one_div] using Nat.Primes.not_summable_one_div
  · exact split_reciprocals_of_density hδ hd

end Manin
