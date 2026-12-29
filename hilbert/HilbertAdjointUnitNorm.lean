import HilbertWhittakerShell
import HilbertAdjointConversion

/-! §29, v1 lines 6730–6751. The exceptional vector is evaluated
in the original character, with the multiplicative measure assigning
mass one to units. No assumption of constancy of the adjoint factors
across representations is made. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]

theorem adjoint_unit_norm (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (σ : L.D.Ω) :
    Integrable (fun y => ‖whittakerAt w L σ (L.h σ) y‖^2) L.P.ν ∧
    (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν) = 1 := by
  obtain ⟨hi,he⟩ := whittaker_shell_mellin w L σ
  have h : (fun y => ‖whittakerAt w L σ (L.h σ) y‖^2) =
      fun y => RCLike.re (whittakerAt w L σ (L.h σ) y) := by
    funext y
    rw [whittakerAt,L.H.vector,unitIndicator]
    by_cases hy : L.Δ⁻¹ * y ∈ unitShell w <;> simp [hy]
  rw [h, integral_re hi, he]
  exact ⟨hi.re, rfl⟩

theorem adjoint_unit_product (S : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ) (d : FinitePlace F → ℕ)
    (L : ∀ w : S, TracePlace w.val (τ w.val) (d w.val))
    (σ : ∀ w : S, (L w).D.Ω) (A z₁ z₂ : FinitePlace F → ℝ)
    (ha : ∀ w ∈ S, A w ≠ 0) :
    (∏ w ∈ S, A w) * (∏ w : S,
      (∫ y, ‖whittakerAt w.val (L w) (σ w) ((L w).h (σ w)) y‖^2 ∂(L w).P.ν) /
        (z₁ w.val * A w.val / z₂ w.val)) =
      (∏ w ∈ S, z₂ w) / (∏ w ∈ S, z₁ w) := by
  rw [← Density.adjoint_deleted_cancel S A z₁ z₂ ha,
    ← prod_coe_sort S (fun w => z₂ w / (z₁ w * A w))]
  congr 1
  refine prod_congr rfl fun w _ => ?_
  rw [(adjoint_unit_norm w.val (L w) (σ w)).2,one_div,inv_div]

end QuadraticTwists.Hilbert.Hecke
