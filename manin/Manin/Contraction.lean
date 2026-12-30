import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! §5, Lemma 5.1. The scalar phase and orthogonal coset cases.
The representation and the local character supply the corresponding
phase identity or vanishing of matrix coefficients. -/

namespace Manin

open MeasureTheory Filter
open scoped InnerProductSpace

variable {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {μ : Measure G} {Ψ : G → E}

/-- For a scalar phase the squared norm factors exactly. -/
theorem norm_integral_sq_of_scalar_phase {θ : G → ℂ} {Φ : E}
    (h : ∀ g, Ψ g = θ g • Φ) :
    ‖∫ g, Ψ g ∂μ‖ ^ 2 = ‖Φ‖ ^ 2 * ‖∫ g, θ g ∂μ‖ ^ 2 := by
  rw [funext h, integral_smul_const, norm_smul, mul_pow, mul_comm]

variable {F : Type*} [AddGroup F] {O : AddSubgroup F} {f : G → F}
    [IsProbabilityMeasure μ] {N b : ℝ}

/-- A common upper bound on the masses of the cosets bounds the squared
norm of the average. The estimate even holds for outer masses. -/
theorem norm_integral_sq_le_of_coset_orthogonal (hi : Integrable Ψ μ)
    (hN : ∀ g, ‖Ψ g‖ = N) (ho : ∀ g g', f g - f g' ∉ O → ⟪Ψ g, Ψ g'⟫_ℂ = 0)
    (hb : ∀ u, μ.real {g | f g - u ∈ O} ≤ b) :
    ‖∫ g, Ψ g ∂μ‖ ^ 2 ≤ N ^ 2 * b := by
  let I := ∫ g, Ψ g ∂μ
  have hpair (g' : G) : ‖⟪I, Ψ g'⟫_ℂ‖ ≤ N ^ 2 * b := by
    let S := {g | f g - f g' ∈ O}
    have hz : ∀ g, g ∉ S → ⟪Ψ g', Ψ g⟫_ℂ = 0 := by
      intro g hg
      rw [← norm_eq_zero, norm_inner_symm, ho g g' hg, norm_zero]
    have hc : ∀ g ∈ S, ‖⟪Ψ g', Ψ g⟫_ℂ‖ ≤ N ^ 2 := by
      intro g _
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hN, hN, sq])
    rw [norm_inner_symm, show I = ∫ g, Ψ g ∂μ from rfl, ← integral_inner hi,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ S) hc).trans
      (mul_le_mul_of_nonneg_left (hb (f g')) (sq_nonneg N))
  calc
    ‖I‖ ^ 2 = ‖⟪I, I⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    _ = ‖∫ g', ⟪I, Ψ g'⟫_ℂ ∂μ‖ := by rw [integral_inner hi]
    _ ≤ N ^ 2 * b * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hpair)
    _ = _ := by simp

/-- The supremum in Lemma 5.1 is finite since each coset has mass at most one. -/
theorem norm_integral_sq_le_coset_sup (hi : Integrable Ψ μ)
    (hN : ∀ g, ‖Ψ g‖ = N) (ho : ∀ g g', f g - f g' ∉ O → ⟪Ψ g, Ψ g'⟫_ℂ = 0) :
    ‖∫ g, Ψ g ∂μ‖ ^ 2 ≤ N ^ 2 * (⨆ u, μ.real {g | f g - u ∈ O}) := by
  refine norm_integral_sq_le_of_coset_orthogonal hi hN ho fun u => ?_
  exact le_ciSup (show BddAbove (Set.range (fun u => μ.real {g | f g - u ∈ O})) from
    ⟨1, by rintro _ ⟨x, rfl⟩; exact measureReal_le_one⟩) u

end Manin
