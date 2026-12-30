import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Basic

/-! Proposition 6.1, step 1. Project onto a character of a compact layer
by averaging the continuous translates with a character weight. -/

namespace Manin
open MeasureTheory Filter
open scoped ComplexConjugate

variable {H X : Type*} [Group H] [MeasurableSpace H] [TopologicalSpace X] [CompactSpace X]
    (σ : Measure H)

/-- The weight χ in the integral yields a transformed function of phase conj χ. -/
noncomputable def fourierProject (χ : H →* ℂ) (Φ : H → C(X,ℂ)) : C(X,ℂ) :=
  ∫ h, χ h • Φ h ∂σ

variable [TopologicalSpace H] [CompactSpace H] [OpensMeasurableSpace H]
    [IsFiniteMeasureOnCompacts σ] {χ : H →* ℂ} {Φ : H → C(X,ℂ)}
    (hχ : Continuous χ) (hΦ : Continuous Φ)

include hχ hΦ

theorem integrable_fourier_weight :
    Integrable (fun h => χ h • Φ h) σ :=
  (hχ.smul hΦ).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem fourierProject_apply (x : X) :
    fourierProject σ χ Φ x = ∫ h, χ h * Φ h x ∂σ := by
  rw [fourierProject, ContinuousMap.integral_apply (integrable_fourier_weight σ hχ hΦ)]
  rfl

/-- The transformation of X may come from a larger group acting through
a single element u of the compact quotient on this orbit. -/
theorem fourierProject_translate [MeasurableMul H] [σ.IsMulLeftInvariant]
    (hn : ∀ h, ‖χ h‖ = 1) (u : H) (T : X → X)
    (hT : ∀ h x, Φ h (T x) = Φ (u * h) x) (x : X) :
    fourierProject σ χ Φ (T x) = conj (χ u) * fourierProject σ χ Φ x := by
  have hg : conj (χ u) * χ u = 1 := by
    rw [Complex.conj_mul', hn, Complex.ofReal_one, one_pow]
  rw [fourierProject_apply σ hχ hΦ, fourierProject_apply σ hχ hΦ,
    ← integral_mul_left_eq_self (μ := σ) (fun h => χ h * Φ h x) u, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  dsimp only
  rw [hT, map_mul, ← mul_assoc, ← mul_assoc, hg, one_mul]

/-- The sign of the character follows from left translation by g. -/
theorem fourierProject_phase [MeasurableMul H] [σ.IsMulLeftInvariant]
    {T : H → X → X} (hn : ∀ h, ‖χ h‖ = 1)
    (hT : ∀ h g x, Φ h (T g x) = Φ (g * h) x) (g : H) (x : X) :
    fourierProject σ χ Φ (T g x) = conj (χ g) * fourierProject σ χ Φ x :=
  fourierProject_translate σ hχ hΦ hn g (T g) (fun h => hT h g) x

/-- In particular, common invariance at an unselected place is preserved. -/
theorem fourierProject_invariant {U : X → X}
    (hU : ∀ h x, Φ h (U x) = Φ h x) (x : X) :
    fourierProject σ χ Φ (U x) = fourierProject σ χ Φ x := by
  rw [fourierProject_apply σ hχ hΦ, fourierProject_apply σ hχ hΦ]
  exact integral_congr_ae (Eventually.of_forall fun h => congrArg (χ h * ·) (hU h x))

end Manin
