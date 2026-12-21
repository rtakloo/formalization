import QuadraticTwists.ScaledSquare
import QuadraticTwists.StationaryPhase

/-! # (2.1) with every obligation of §§6-8 discharged

The stationary phase expansion comes from §6, the finite leading-sum
decomposition from §8. Neither is a premise.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.StationaryPhase
open Real TraceError

variable {η ε : ℝ}

/-- **(2.1) with no internal obligation left.** The Mellin line shift is
the contour premise already carried by `External`. -/
theorem equation_2_1_free (hη : 0 < η) (he : 0 < ε) (H : SquareTrace.External)
    (F : Active.Fourier) (h : Cost.DivisorBound) :
    SquareConclusion η ε :=
  Reduction.equation_2_1_free hη he H h
    (square hη ⟨H.first.contour,H.poisson,F⟩) H.first.contour

end QuadraticTwists.Arithmetic.StationaryPhase
