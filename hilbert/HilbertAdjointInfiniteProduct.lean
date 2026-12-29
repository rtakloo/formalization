import HilbertAdjointNormProduct

/-! §29, v1 lines 6730–6760. The product over all finite places is
of normalized local integrals. No Euler product at the edge of the
critical strip is asserted. The automorphic norm identity is an input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 600000

section Local
variable (S : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ) (d : FinitePlace F → ℕ)
    (L : ∀ w : S, TracePlace w.val (τ w.val) (d w.val))
    (σ : ∀ w : S, (L w).D.Ω) (A z₁ z₂ : FinitePlace F → ℝ)
    (g : ∀ w : FinitePlace F, w ∉ S → AdjointGoodData w)

def adjointFiniteRatio (w : FinitePlace F) : ℂ :=
  if hw : w ∈ S then
    ↑((∫ y, ‖whittakerAt w (L ⟨w,hw⟩) (σ ⟨w,hw⟩)
      ((L ⟨w,hw⟩).h (σ ⟨w,hw⟩)) y‖^2 ∂(L ⟨w,hw⟩).P.ν) /
        (z₁ w * A w / z₂ w))
  else adjointGoodRatio w (g w hw)

theorem adjoint_finite_hasProd :
    HasProd (adjointFiniteRatio S τ d L σ A z₁ z₂ g)
      (↑(∏ w : S, (∫ y, ‖whittakerAt w.val (L w) (σ w) ((L w).h (σ w)) y‖^2 ∂(L w).P.ν) /
        (z₁ w.val * A w.val / z₂ w.val)) : ℂ) := by
  have h : ∀ w ∉ S, adjointFiniteRatio S τ d L σ A z₁ z₂ g w = 1 := by
    intro w hw
    rw [adjointFiniteRatio,dif_neg hw,adjoint_good_ratio]
  have p := hasProd_prod_of_ne_finset_one h
  rw [← prod_coe_sort S] at p
  simp only [adjointFiniteRatio, dif_pos (Subtype.property _)] at p
  rw [Complex.ofReal_prod]
  exact p
end Local

/-- Conditional only on the uncollapsed Whittaker norm identity and
local data. J is the incomplete adjoint value. R is the archimedean
zeta quotient, shared by the whole event. -/
theorem adjoint_global_event {ι : Type*} (s : Finset ι)
    (S : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ) (d : FinitePlace F → ℕ)
    (L : ∀ w : S, TracePlace w.val (τ w.val) (d w.val))
    (σ : ι → ∀ w : S, (L w).D.Ω) (A : ι → FinitePlace F → ℝ)
    (g : ι → ∀ w : FinitePlace F, w ∉ S → AdjointGoodData w)
    (k : InfinitePlace F → ℕ) (hk : ∀ v, 0 < k v) (he : ∀ v, Even (k v))
    (B : ι → InfinitePlace F → ℝ) (R : InfinitePlace F → ℝ)
    (z₁ z₂ : FinitePlace F → ℝ) (ρ₂ J : ι → ℝ)
    (c Δ ζ Z : ℝ) (hc : 0 < c) (hΔ : 0 < Δ) (hζ : 0 < ζ)
    (hz : ζ = Z * ∏ w ∈ S, z₂ w) (hr : ∀ v, 0 < R v)
    (ha : ∀ i ∈ s, ∀ w ∈ S, A i w ≠ 0)
    (hb : ∀ i ∈ s, ∀ v, B i v ≠ 0)
    (hn : ∀ i ∈ s, 1 = c * ρ₂ i * (J i * (∏ w ∈ S, A i w) * (∏ v, B i v)) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker (k v/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (R v * B i v)) *
      (∏' w, adjointFiniteRatio S τ d L (σ i) (A i) z₁ z₂ (g i) w).re) :
    ∀ i ∈ s, ρ₂ i / (Δ * (∏ w ∈ S, z₁ w) *
        (∏ v, ((k v : ℝ) - 1) / (4 * Real.pi) *
          ((4 * Real.pi) ^ k v / Real.Gamma (k v)))) * (J i / Z) =
      ((4 * Real.pi) ^ Fintype.card (InfinitePlace F) /
        ((c * ∏ v, (R v)⁻¹) * Δ * ζ)) / (∏ v, ((k v : ℝ) - 1)) := by
  refine Density.adjoint_event_conversion s S k _ Δ ζ Z z₁ z₂ ρ₂ J A
    (mul_pos hc (prod_pos fun v _ => inv_pos.mpr (hr v))) hΔ hζ hz ha ?_
  intro i hi
  have e := hn i hi
  rw [(adjoint_finite_hasProd S τ d L (σ i) (A i) z₁ z₂ (g i)).tprod_eq,
    Complex.ofReal_re] at e
  have p := adjoint_norm_product S τ d L (σ i) (A i) z₁ z₂ (ha i hi)
    k hk he (B i) R (hb i hi) ∅ (fun w => g i w.val.val w.val.property) 1 (J i) c (ρ₂ i)
  simp only [adjoint_good_ratio,prod_const_one,Complex.one_re,mul_one,one_mul] at p
  rw [p] at e
  rw [e,mul_assoc _ (J i * _),mul_assoc (J i),Density.adjoint_deleted_cancel S _ _ _ (ha i hi)]
  ring

end QuadraticTwists.Hilbert.Hecke
