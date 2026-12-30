import Manin.Specialization

/-! Conditional analytic conclusion of Theorem 1, arXiv:2612.37749v1, pp. 2–4. -/

namespace Manin

open Asymptotics Filter

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
  [TopologicalSpace A] [TopologicalSpace V] [SMul ℝ V]

/-- Deduce (3) from the full continuous-test version of (5) and positivity
of Θ. Both hypotheses concern the same data. The arithmetic construction of
the data, (5), and positivity are separate obligations. -/
theorem count_asymptotic_of_formula5 {D : CountingData P A V}
    (h5 : Formula5 D) (hTheta : 0 < D.alpha * D.beta * D.tau) :
    (fun B : ℝ => ((D.window B).card : ℝ)) ~[atTop]
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) :=
  asymptotic_of_normalized hTheta (normalizedCount_of_formula5 h5)

end Manin
