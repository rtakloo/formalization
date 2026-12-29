import HilbertMixedOriginal
import HilbertWhittakerShell

/-! §25. The exceptional identity cell before integration. The inverse
in Plancherel inversion puts the negative unipotent on the left of
the dilation. The sign in the unit average comes from this inverse. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
set_option maxHeartbeats 600000

def mixedDiag (z : K) (hz : z ≠ 0) : L.D.G :=
  L.H.e (projAt w ⟨diagAt w z⁻¹,by simp [diagAt,det_fin_two,hz]⟩)

theorem mixed_identity_coeff (σ : L.D.Ω) (z u : K) (hz : z ≠ 0) :
    inner (𝕜:=ℂ) (L.h σ) (L.D.ρ σ (mixedDiag w L z hz * L.P.N u)⁻¹ (L.h σ)) =
      unitIndicator w z * unitAverage w L.ψ (-u) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hi : (L.P.N u)⁻¹ = L.P.N (-u) := by
    simpa only [neg_neg] using place_unip_inv w L (-u)
  let v := L.D.ρ σ (mixedDiag w L z hz)⁻¹ (L.h σ)
  have hv (y : K) : L.P.W σ v y = unitIndicator w (y / z⁻¹) := by
    unfold v mixedDiag
    rw [L.dilate σ z⁻¹ (inv_ne_zero hz),L.H.vector]
  rw [_root_.mul_inv_rev,hi,L.D.rep,L.P.iso,L.H.vector]
  calc
    _ = ∫ y, unitIndicator w z *
        (unitShell w).indicator (fun x => L.ψ (-u*x)) y ∂L.P.ν := by
      apply integral_congr_ae
      filter_upwards [L.P.action σ (-u) v] with y hy
      rw [hy,hv,mul_comm y (-u)]
      by_cases hm : y ∈ unitShell w
      · have he : y / z⁻¹ ∈ unitShell w ↔ z ∈ unitShell w := by
          change ‖y / z⁻¹‖ = 1 ↔ ‖z‖ = 1
          rw [div_inv_eq_mul,norm_mul,show ‖y‖ = 1 from hm,one_mul]
        simp only [unitIndicator,Set.indicator,hm,he,if_true,map_one,one_mul]
        exact mul_comm _ _
      simp [unitIndicator,hm]
    _ = _ := by
      have hp := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
      rw [integral_const_mul,integral_indicator (shell_meas w),L.H.density,integral_smul_measure,
        ENNReal.toReal_ofReal (inv_pos.mpr hp).le,Complex.real_smul]
      rfl

theorem mixed_identity (z u : K) :
    mixedOriginal w L (mixedMatrix z none u) =
      unitIndicator w z * (L.B.f 1 * unitAverage w L.ψ (-u)) := by
  by_cases hz : z ≠ 0
  · rw [mixedOriginal,dif_pos (mixedMatrix_invertible z none u hz)]
    have he : L.H.e (projAt w ⟨mixedMatrix z none u,mixedMatrix_invertible z none u hz⟩) =
        mixedDiag w L z hz * L.P.N u := by
      rw [mixedDiag,L.H.unip,unipAt,← L.H.mul]
      apply congrArg L.H.e
      apply congrArg (projAt w)
      apply Subtype.ext
      simp only [mixedMatrix,mixedCell,mul_one]
      rfl
    rw [originalAt,Function.comp_apply,he]
    let P := (placeModel w L).P
    let g : P.G := mixedDiag w L z hz * L.P.N u
    change P.f g = unitIndicator w z * (P.f 1 * unitAverage w L.ψ (-u))
    have hc (σ : P.Ω) : inner (𝕜:=ℂ) (P.h σ) (P.ρ σ g⁻¹ (P.h σ)) =
        unitIndicator w z * unitAverage w L.ψ (-u) := mixed_identity_coeff w L σ z u hz
    rw [local_inversion P g,local_identity]
    simp_rw [hc,integral_mul_const]
    ring
  simp [not_ne_iff.mp hz,mixedOriginal,mixedMatrix_det,unitIndicator,unitShell]

end QuadraticTwists.Hilbert.Hecke
