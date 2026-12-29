import HilbertMixedWeylScalar

/-! §23. The direct torus scalar and the identity-cell local WT and
WW integrals in the conductor-zero normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal

theorem mixed_identity_direct (u : K) :
    Integrable (fun y => mixedOriginal w L (mixedMatrix y⁻¹ none u)) L.P.ν ∧
    (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ none u) ∂L.P.ν) =
      L.B.f 1 * unitAverage w L.ψ (-u) := by
  have hm := shell_mass w (placeModel w L)
  rw [place_torus_measure] at hm
  change (∫ z, unitIndicator w z ∂L.P.ν) = 1 at hm
  have hi : Integrable (unitIndicator w) L.P.ν :=
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have he (y : K) : unitIndicator w y⁻¹ = unitIndicator w y := by
    simp [unitIndicator,unitShell,Set.indicator,norm_inv]
  simp_rw [mixed_identity w L,he]
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const,hm,one_mul]

theorem mixed_identity_scalar (hc : BallConductor (F:=F) w τ d) :
    Integrable (fun y => mixedOriginal w L (mixedMatrix y⁻¹ none 0)) L.P.ν ∧
    (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ none 0) ∂L.P.ν) = L.B.f 1 ∧
    L.B.f 1 = ∫ σ, (L.B.A σ:ℂ) ∂L.pl := by
  have h := mixed_identity_direct w L 0
  rw [neg_zero,mixed_average_at_zero w L hc,mul_one] at h
  exact ⟨h.1,h.2,local_identity (placeModel w L).P⟩

theorem mixed_identity_wt (hc : BallConductor (F:=F) w τ d) :
    (∫ u, L.ψ u * (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ none u) ∂L.P.ν) ∂μ) =
      (↑((1-q⁻¹)⁻¹):ℂ) * L.B.f 1 := by
  have h := place_normalized_character w L hc
  simp_rw [fun u => (mixed_identity_direct w L u).2]
  exact mixed_fourier w L.ψ h (conductor_character w h).1 _

theorem mixed_identity_unip (u : K) : L.B.f (L.P.N u) = L.B.f 1 * unitAverage w L.ψ (-u) := by
    have ha := mixed_identity w L 1 u
    rw [mixedOriginal,dif_pos (mixedMatrix_invertible 1 none u one_ne_zero),
      originalAt,Function.comp_apply,unitIndicator,
      Set.indicator_of_mem (show (1:K) ∈ unitShell w from norm_one),one_mul] at ha
    refine Eq.trans ?_ ha
    rw [L.H.unip,unipAt]
    apply congrArg L.B.f
    apply congrArg L.H.e
    apply congrArg (projAt w)
    apply Subtype.ext
    simp [mixedMatrix_none]

theorem mixed_identity_ww (hc : BallConductor (F:=F) w τ d) :
    (∫ u, L.ψ u * L.B.f (L.P.N u) ∂μ) = (↑((1-q⁻¹)⁻¹):ℂ) * L.B.f 1 := by
  have h := place_normalized_character w L hc
  simp_rw [mixed_identity_unip w L]
  exact mixed_fourier w L.ψ h (conductor_character w h).1 _

theorem mixed_identity_ww_integrable (hc : BallConductor (F:=F) w τ d) :
    Integrable (fun u => L.ψ u * L.B.f (L.P.N u)) μ := by
  have h := place_normalized_character w L hc
  have hi : Integrable (fun u => L.ψ u * (1 * unitAverage w L.ψ (-u))) μ := by
    apply Integrable.of_integral_ne_zero
    rw [mixed_fourier w L.ψ h (conductor_character w h).1,mul_one]
    have hq : 1 < q := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)).ne')
  refine (hi.const_mul (L.B.f 1)).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [mixed_identity_unip w L,one_mul,mul_left_comm]

theorem mixed_identity_direct_integrable (hc : BallConductor (F:=F) w τ d) :
    Integrable (fun p : K × K => L.ψ p.2 *
      mixedOriginal w L (mixedMatrix p.1⁻¹ none p.2)) (L.P.ν.prod μ) := by
  have hm := shell_mass w (placeModel w L)
  rw [place_torus_measure] at hm
  change (∫ z, unitIndicator w z ∂L.P.ν) = 1 at hm
  have hi : Integrable (unitIndicator w) L.P.ν :=
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have he (y : K) : unitIndicator w y⁻¹ = unitIndicator w y := by
    simp [unitIndicator,unitShell,Set.indicator,norm_inv]
  refine (hi.mul_prod (mixed_identity_ww_integrable w L hc)).congr
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [mixed_identity w L,he,mixed_identity_unip w L,mul_left_comm]

theorem mixed_identity_wt_swap (hc : BallConductor (F:=F) w τ d) :
    (∫ y, (∫ u, L.ψ u * mixedOriginal w L (mixedMatrix y⁻¹ none u) ∂μ) ∂L.P.ν) =
      (↑((1-q⁻¹)⁻¹):ℂ) * L.B.f 1 := by
  have hi := mixed_identity_direct_integrable w L hc
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  simp_rw [integral_const_mul]
  exact mixed_identity_wt w L hc

end QuadraticTwists.Hilbert.Hecke
