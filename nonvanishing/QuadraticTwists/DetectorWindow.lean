import QuadraticTwists.Projected

/-! # One- and two-dimensional windows of the detector -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Finset Real Filter Topology
open scoped Classical

def window (X a b : ℝ) (closed : Bool) : Finset ℕ :=
  (primes (X^2)).filter fun p =>
    (if closed then a ≤ time X p else a < time X p) ∧ time X p ≤ b

def I0 (X : ℝ) := window X (1/100) (1/2) true
def I1 (X : ℝ) := window X (1/2) 1 false
def I2 (X : ℝ) := window X 1 (3/2) false
def I3 (X : ℝ) := window X (1/4) (1/2) false
def I4 (X : ℝ) := window X (3/4) 1 false
def I01 (X : ℝ) := window X (1/100) 1 true

def wt (D E : Twist) (p : ℕ) := alpha D p * alpha E p
def wm (X : ℝ) (D E : Twist) (S : Finset ℕ) (k : ℕ) :=
  ∑ p ∈ S, wt D E p * time X p ^ k
def rectSum (X : ℝ) (D E : Twist) (S T : Finset ℕ) :=
  ∑ p ∈ S, ∑ r ∈ T, wt D E p * wt D E r * (time X p + time X r - 1)^2
def rectLeft (X : ℝ) (D E : Twist) (S T : Finset ℕ) :=
  ∑ p ∈ S, ∑ r ∈ T, wt D E p * wt D E r * (time X p)^2
def triSum (X : ℝ) (D E : Twist) :=
  ∑ p ∈ I1 X, ∑ r ∈ I1 X, if time X p < time X r then
    wt D E p * wt D E r * (time X p + time X r - 1)^2 else 0

end QuadraticTwists.Arithmetic.Joint
