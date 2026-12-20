import QuadraticTwists.DiffTraceShift

/-!
# The contour move for the diagonal of §21.1

The diagonal of §21.1 is shifted on a line whose integrand carries the
zeta factor, which is unbounded on a vertical strip but grows at most
polynomially there.  `PolyShift` is the contour identity for that case;
it is the statement of `DiffTrace.GaussianShift` with the bound on the
strip relaxed from a constant to a polynomial, and `shift_of_poly`
derives the bounded case from it, so the two never have to be assumed
side by side.
-/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Finset Set

/-- Polynomial growth across the strip from `2` to `a`. -/
def stripGrowth (a : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ C*(1+‖z‖^d)

/-- Standard contour residue theorem for `e^(s²) P(s²) F(s)/s^(j+1)`,
`deg P ≤ j/2`, with `F` of polynomial growth across the strip.  The right
side is its ordinary Taylor coefficient at order `j`. -/
def PolyShift : Prop :=
  ∀ (a : ℝ) (F : ℂ → ℂ) (j : ℕ) (p : ℕ → ℂ), a ≠ 0 →
    (∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) →
    stripGrowth a F →
    gaussianLine j p 2 F - gaussianLine j p a F =
      if a < 0 then ∑ n ∈ range (j/2+1), gaussianCoeff p n *
        (iteratedDeriv (j-2*n) F 0 / ((j-2*n).factorial:ℂ))
      else 0

/-- A bounded function grows polynomially across the strip. -/
theorem growth_of_bounded {a : ℝ} {F : ℂ → ℂ}
    (h : ∃ B : ℝ, ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) : stripGrowth a F := by
  obtain ⟨B,hB⟩ := h
  refine ⟨max B 0,0,le_max_right _ _,fun z hz => ?_⟩
  have h1 := (hB z hz).trans (le_max_left B 0)
  have h2 : (0:ℝ) ≤ max B 0 := le_max_right _ _
  simpa using h1.trans (by linarith)

/-- **The bounded contour move is a case of the polynomial one.** -/
theorem shift_of_poly (H : PolyShift) : GaussianShift := by
  intro a F j p ha hd hb
  exact H a F j p ha hd (growth_of_bounded hb)

end QuadraticTwists.DiffTrace
