import QuadraticTwists.Petersson
import QuadraticTwists.Poisson
import Mathlib.MeasureTheory.Integral.Prod

/-! # The two-dimensional sums in §§5 and 9 -/
noncomputable section
namespace QuadraticTwists.DoublePoisson
open Arithmetic Poisson Real MeasureTheory
open scoped ContDiff

/-- The original lattice sum before the common Petersson factor. -/
def original (D E : Primitive) (v c : ℕ) (F : ℝ × ℝ → ℂ) (p : ℕ × ℕ) :=
  D.χ p.1 * E.χ p.2 * (Petersson.kloosterman (v*p.1) p.2 c / c) * F (p.1,p.2)

/-- The Fourier integral with period N. -/
def transform (N : ℕ) (F : ℝ × ℝ → ℂ) (z : ℤ × ℤ) :=
  ∫ x : ℝ, ∫ y : ℝ, F (x,y) *
    Complex.exp (-(2 * (π:ℂ) * Complex.I * ((z.1:ℂ)*x + (z.2:ℂ)*y) / (N:ℂ)))

/-- Standard Poisson summation on a translate of Nℤ × Nℤ, in negative
Fourier convention. The two sums converge absolutely for smooth
compactly supported tests. -/
def Formula : Prop :=
  ∀ (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F → HasCompactSupport F →
  ∀ N : ℕ, 0 < N → ∀ r s : ℤ,
    Summable (fun p : ℤ × ℤ => F ((r + (N:ℤ)*p.1:ℤ), (s + (N:ℤ)*p.2:ℤ))) ∧
    HasSum (fun z : ℤ × ℤ => phase N z.1 r * phase N z.2 s / (N:ℂ)^2 * transform N F z)
      (∑' p : ℤ × ℤ, F ((r + (N:ℤ)*p.1:ℤ), (s + (N:ℤ)*p.2:ℤ)))

end QuadraticTwists.DoublePoisson
