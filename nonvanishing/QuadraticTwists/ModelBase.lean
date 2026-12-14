import QuadraticTwists.TypicalBase

/-! # The normalized Chebyshev recurrence and finite quadrature in §10 -/
noncomputable section
namespace QuadraticTwists.Typical
open Finset

/-- The polynomial Uₖ(x/2) in the manuscript's normalization. -/
def U : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k+2, x => x * U (k+1) x - U k x

/-- The independent model extends a real prime assignment to all
positive integers by the Hecke recurrence. -/
def coefficient (x : ℕ → ℝ) (m : ℕ) :=
  ∏ p ∈ m.primeFactors, U (m.factorization p) (x p)

def OneQuadrature : Prop :=
  ∀ N : ℕ, ∃ (n : ℕ) (μ : Law n) (t : Fin n → ℝ), (∀ i, |t i| ≤ 2) ∧
    ∀ k ∈ Icc 1 N, μ.avg (fun i => U k (t i)) = 0

end QuadraticTwists.Typical
