import HilbertWhittakerShell
import HilbertTraceShift

/-! §24. The original action by the forward different shift supplies
a local reference of Whittaker value one. The unshifted shell need
not have that value at one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (σ : L.D.Ω)
local notation "K" => fieldAt w

theorem whittaker_reference (y : K) :
    whittakerAt w L σ (L.D.ρ σ (originalEquiv w L (deltaClass w L)) (L.h σ)) y =
      unitIndicator w y := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  have hs : originalEquiv w L (deltaClass w L) =
      (L.H.e (projAt w (deltaShiftRep w L.Δ⁻¹ (inv_ne_zero hΔ))))⁻¹ := by
    apply inv_injective
    rw [inv_inv,← map_inv,deltaClass,shift_inv,shiftAt]
    change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w _)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [whittakerAt,hs]
  refine (L.dilate σ L.Δ⁻¹ (inv_ne_zero hΔ) _).trans ?_
  rw [L.H.vector,mul_comm L.Δ⁻¹,mul_div_cancel_right₀ _ (inv_ne_zero hΔ)]

theorem whittaker_reference_one :
    whittakerAt w L σ (L.D.ρ σ (originalEquiv w L (deltaClass w L)) (L.h σ)) 1 = 1 := by
  rw [whittaker_reference,unitIndicator,
    Set.indicator_of_mem (show (1:K) ∈ unitShell w from norm_one)]

theorem whittaker_raw_one_zero (hd : 0 < d) :
    whittakerAt w L σ (L.h σ) 1 = 0 := by
  have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h : L.Δ⁻¹ ∉ unitShell w := by
    change ‖L.Δ⁻¹‖ ≠ 1
    rw [norm_inv,L.hd]
    exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq hd.ne')).ne
  rw [whittakerAt,mul_one,L.H.vector,unitIndicator,Set.indicator_of_not_mem h]

end QuadraticTwists.Hilbert.Hecke
