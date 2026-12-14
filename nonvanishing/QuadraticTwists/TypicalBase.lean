import QuadraticTwists.Linear
import QuadraticTwists.Threshold

/-! # Notation for the short prime sum and smooth polynomial in §10 -/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Finset Real Squarefree

def profileOf (B : Box) (w : ℝ → ℝ) (m : Divisor B.Place) :=
  cut B.p B.X m * w (log (index B.p m) / log B.X)

def taperedOf (B : Box) (w : ℝ → ℝ) (l : ℕ → ℝ) :=
  ∑ m, Squarefree.coeff B.p (profileOf B w) m *
    ∏ p : B.Place, if m p then alpha B.J.D p.val * l p.val else 1

def profile (B : Box) (j : ℕ) (d : Divisor B.Place) := profileOf B (taper j) d
def tapered (B : Box) (j : ℕ) (l : ℕ → ℝ) := taperedOf B (taper j) l

def rotation (X u p : ℝ) := Complex.exp (((u*(log p/log X):ℝ):ℂ)*Complex.I)
def euler (B : Box) (u : ℝ) (l : ℕ → ℝ) :=
  ∏ p : B.Place, (1 + rotation B.X u (B.p p) *
    (((2 - B.p p*(alpha B.J.D p.val*l p.val))/(B.p p-1):ℝ):ℂ))

def small (B : Box) (Y : ℝ) := B.support.filter fun p : ℕ => (p:ℝ) ≤ Y
def primeSum (B : Box) (Y : ℝ) (l : ℕ → ℝ) :=
  ∑ p ∈ small B Y, alpha B.J.D p * l p
def amp (J : ℕ) (s : ℝ) := (1+s/J)^J

def Hecke (l : ℕ → ℝ) : Prop :=
  ∀ r t : ℕ, 0 < r → 0 < t →
    l r * l t = ∑ u ∈ r.divisors, if u ∣ t then l (r/u*(t/u)) else 0

/-- Product quadrature at finitely many primes. The amplitudes model
normalized Hecke eigenvalues. Only the requested initial segment
of their orthogonality to the constant is imposed. -/
structure Model (K : ℝ) where
  n : ℕ
  μ : Law n
  l : Fin n → ℕ → ℝ
  one : ∀ i, l i 1 = 1
  hecke : ∀ i, Hecke (l i)
  mean : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ K →
    μ.avg (fun i => l i m) = if m = 1 then 1 else 0
  bound : ∀ p : ℕ, Nat.Prime p → ∀ i, |l i p| ≤ 2
  variance : ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ K →
    μ.avg (fun i => (l i p)^2) = 1
  independent : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ K) →
    ∀ f : ↥S → ℝ → ℝ,
      μ.avg (fun i => ∏ p : ↥S, f p (l i p.val)) =
        ∏ p : ↥S, μ.avg (fun i => f p (l i p.val))

def Quadrature : Prop := ∀ K : ℝ, 2 ≤ K → Nonempty (Model K)

end QuadraticTwists.Typical
