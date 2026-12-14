import QuadraticTwists.FiniteTrace

/-! # The finite sum over stationary candidates -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Finset DoublePoisson Arithmetic
open Arithmetic.Sieve (K)
open Poisson (Period Primitive)
open scoped Classical

variable {Q : ℕ} {D E : Primitive}

def interior (J L : Instance) (i : Period Q D) (e : Period Q E) (u v : ℕ) (ξ : ℝ) :=
  ∑ j ∈ Window.moduli (K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ j,
    ∑ z ∈ (kept J Q v j b).filter (fun z => (j+1,z) ∈ SaddleSum.candidates (Q^2*v)),
      packet Dyadic.partition J L i e u v (j+1) b z

end QuadraticTwists.Frequency
