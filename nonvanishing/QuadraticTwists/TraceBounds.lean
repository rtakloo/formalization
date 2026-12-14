import QuadraticTwists.LeadingSums
import QuadraticTwists.StationaryPhase
import QuadraticTwists.CharacterUnique

/-! # The trace estimates (2.1)–(2.4)

These statements use only trace, special-function and transform inputs.
The square estimates are uniform in the conductor. In the mixed estimate
the threshold and constant may depend on the fixed pair of twists.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.TraceBounds
open Finset Real Sieve TraceError

variable {η ε A : ℝ}

/-- The second-moment assertion of Theorem 2.1, with both cutoff restrictions. -/
theorem equation_2_1 (hη : 0 < η) (he : 0 < ε) (H : SquareTrace.External)
    (F : Active.Fourier) : SquareConclusion η ε :=
  DualFinal.equation_2_1 hη he H Cost.divisorBound
    (StationaryPhase.square hη ⟨H.first.contour,H.poisson,F⟩)
    (DualFinal.square_main hη he H.first.contour)

/-- The first moment has a separate index range, independent of R. -/
theorem equation_2_2 (hη : 0 < η) (hA : 0 < A) (H : FirstMoment.External) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      sign J.F J.D = 1 → ∀ r : ℕ, 1 ≤ r → (J.D.q:ℝ)*r ≤ K J ^ (1-η) →
      ‖(∑ i, (weight J.F i : ℂ) * eigen J.F i r * J.X.central i) -
        2*J.D.value r / (Real.sqrt (r:ℝ) : ℂ)‖ ≤ C * K J ^ (-A) :=
  FirstMoment.equation_2_2 hη hA H

theorem equation_2_3 (hη : 0 < η) (he : 0 < ε) (H : SquareTrace.External)
    (F : Active.Fourier) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)^2*r ≤ K J ^ (1-η) →
      |squareError J r| ≤ C * K J ^ (-(1/2:ℝ)+ε) * J.D.q * √(r:ℝ) :=
  StationaryPhase.equation_2_3 hη he H F Cost.divisorBound

/-- Unequal twists in either order. -/
theorem equation_2_4 (P : Pair) (he : 0 < ε) (H : MixedReduction.External)
    (F : Active.Fourier) : MixedConclusion P.D₁ P.D₂ ε :=
  DualFinal.both_orders P he H Cost.divisorBound classification
    (fun X Y _ => StationaryPhase.pair X Y ⟨H.first.contour,H.poisson,F⟩)
    (fun X Y _ => DualFinal.mixed_main X Y he H.first.contour)

/-- The diagonal choices of i,j in (2.4), allowing the larger period
of a pair containing the given twist. -/
theorem equation_2_4_square (D : Twist) (he : 0 < ε) (H : SquareTrace.External)
    (F : Active.Fourier) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, J.D = D → K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ Q R : ℝ, (D.q:ℝ) ≤ Q → 1 ≤ R → R ≤ Q ^ (-(4/3:ℝ)) * K J ^ (2/3:ℝ) →
      Aggregate.weighted R (squareError J) ≤ C * K J ^ (-(1/3:ℝ) + ε) * √R :=
  MixedReduction.square_fixed D (equation_2_1 (by norm_num) he H F)

end QuadraticTwists.Arithmetic.TraceBounds
