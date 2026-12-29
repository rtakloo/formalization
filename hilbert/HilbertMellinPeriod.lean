import HilbertMellinNorm
import HilbertMellinClass
import HilbertMellinContinuation

/-! §24, both identities of (coeff). The Eulerian property and
unfolding are the separate standard inputs of Cogdell, Lectures on
Integral Representations of L-functions, §1.1.1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [MeasurableSpace (mellinClass F)]
    (dm : Measure (mellinClass F)) (φ : TraceQuotient F → ℂ)

def mellinPeriod (s : ℂ) : ℂ :=
  ∫ y, φ (mellinPoint (F:=F) y) * (mellinClassNorm (F:=F) y : ℂ) ^ s ∂dm

theorem mellinPeriod_zero :
    mellinPeriod dm φ 0 = ∫ y, φ (mellinPoint (F:=F) y) ∂dm := by
  simp [mellinPeriod]

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (h : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)
variable (R : InfinitePlace F → RealPGL → ℂ) (l : InfinitePlace F → ℕ)
    (hl : ∀ v, 0 < l v)
    (profile : ∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (l v) y)
    (ν : ∀ w : {w : FinitePlace F // w ∉ E}, Measure (fieldAt w.val)) (α β : {w : FinitePlace F // w ∉ E} → ℂ) (B : ℝ)
    (hlocal : ∀ w : {w : FinitePlace F // w ∉ E}, ∀ u : ℂ, B < u.re →
      goodMellin w.val (W w.val) (ν w) (u - 1/2) = goodEuler w.val (α w) (β w) u)
    (det : ∀ w, α w * β w = 1)
    (Lfin : ℂ → ℂ)
    (hprod : ∀ u : ℂ, B < u.re →
      HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (α w) (α w)⁻¹ u) (Lfin u))
    (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    (A : Set (AdeleRing (𝓞 F) F))
    (good : ∀ w ∉ E, ∀ k ∈ unitAt w, W w k = 1)
    (hp : Differentiable ℂ (mellinPeriod dm φ))
    (hf : Differentiable ℂ Lfin)
    (C : ℝ)
    (unfoldingLaw : ∀ r : ℂ, (∀ g : TraceGroup F, whittakerAxis ψ μ A φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) →
      ∀ u : ℂ, C < u.re →
        mellinPeriod dm φ (u - 1/2) = r * mellinProduct E τ L W R ν (u - 1/2))

include h hD shell hl profile hlocal det hprod hp hf unfoldingLaw in
theorem mellinPeriod_central (ρ : ℂ)
    (factor : ∀ g : TraceGroup F, whittakerAxis ψ μ A φ g =
        ρ * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) :
    (∫ y, φ (mellinPoint (F:=F) y) ∂dm) =
      ρ * ((∏ v, Real.Gamma (l v) / (2 * Real.pi) ^ l v : ℝ) : ℂ) * Lfin (1/2) := by
  rw [← mellinPeriod_zero]
  apply mellin_central l hl (absDiscWW F) (zero_lt_one.trans_le (disc_bound F)) ρ
    (mellinPeriod dm φ) Lfin hp hf (max (-1) (max B C))
  intro s hs
  obtain ⟨hs₁,hs₂⟩ := max_lt_iff.mp hs
  obtain ⟨hb,hc⟩ := max_lt_iff.mp hs₂
  have hu : C < (s + 1/2 : ℂ).re := by
    simpa using (show C < s.re + 1/2 by linarith)
  have he := unfoldingLaw ρ factor (s + 1/2) hu
  rw [add_sub_cancel_right] at he
  rw [he,mellinProduct_eq E τ L σ h hD W shell R l hl profile ν α β B hlocal det
    Lfin hprod s hs₁ (by linarith)]

include h hD shell hl profile hlocal det hprod hp hf unfoldingLaw good in
theorem coefficient_pair
    (eulerian : ∃ ρ : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ μ A φ g =
        ρ * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) :
    ∃! ρ : ℂ,
      (∫ x in A, conj (ψ x) * φ (traceAxis E τ L x) ∂μ) =
        ρ * (Real.exp (-2*Real.pi*Module.finrank ℚ F) : ℂ) ∧
      (∫ y, φ (mellinPoint (F:=F) y) ∂dm) =
        ρ * ((∏ v, Real.Gamma (l v) / (2 * Real.pi) ^ l v : ℝ) : ℂ) * Lfin (1/2) := by
  obtain ⟨ρ,factor⟩ := eulerian
  have lowest (v : InfinitePlace F) : R v 1 = lowestWhittaker (l v) 1 := by
    simpa only [mellinDiag_one] using profile v 1 one_ne_zero
  have hw := whittaker_coefficient E τ L σ W good shell ψ μ A φ R ρ factor l lowest
  refine ⟨ρ,⟨hw,?_⟩,?_⟩
  · exact mellinPeriod_central dm φ E τ L σ h hD W shell R l hl profile ν α β B
      hlocal det Lfin hprod ψ μ A hp hf C unfoldingLaw ρ factor
  · intro r hr
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (hr.1.symm.trans hw)

end QuadraticTwists.Hilbert.Hecke
