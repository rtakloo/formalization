import QuadraticTwists.TypicalBase

/-! # Two moment bounds for the typical size argument in §10 -/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Arithmetic.TraceError Real Filter Topology Finset

/-- Both moments are Petersson sums. The same short sum s occurs in
the variance and in the tilt. The constant is uniform along the sequence. -/
def UniformBoundsFor (J : ℕ → Instance) (P : Finset ℕ) (w : ℝ → ℝ) (a t : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
    let B := box (J k) P a
    let R := log (log (K (J k)))
    ∃ (s : Fin (J k).F.d → ℝ) (d : ℕ), 4*R ≤ (d:ℝ) ∧
      mean (J k).F (fun i => (s i)^2) ≤ C*R ∧
      mean (J k).F (fun i => (taperedOf B w (eigen (J k).F i))^2 *
        (amp d (s i))^2) ≤ C * exp ((3+2*t)*R)

def UniformBounds (J : ℕ → Instance) (P : Finset ℕ) (j : ℕ) (a t : ℝ) : Prop :=
  UniformBoundsFor J P (taper j) a t

end QuadraticTwists.Typical
