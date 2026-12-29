import HilbertMixedIdentity
import HilbertMixedFourier
import HilbertConductorCharacter

/-! §§23–25. Absolute convergence and value of the shifted identity cell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal
local notation "ν" => (differentScale (fun _ => d) w • μ)

theorem mixed_identity_inner (u : K) :
    (∫ z, mixedOriginal w L (mixedMatrix z none u) ∂L.P.ν) =
      L.B.f 1 * unitAverage w L.ψ (-u) := by
  have hm := shell_mass w (placeModel w L)
  rw [place_torus_measure] at hm
  change (∫ z, unitIndicator w z ∂L.P.ν) = 1 at hm
  simp_rw [mixed_identity w L]
  rw [integral_mul_const,hm,one_mul]

theorem mixed_identity_value (hc : BallConductor (F:=F) w τ d) :
    (∫ b, τ b * (∫ z, mixedOriginal w L (mixedMatrix z none b * rowScale L.Δ 1) ∂L.P.ν)
      ∂ν) = (↑(Real.sqrt (q ^ d)) : ℂ) * (↑((1-q⁻¹)⁻¹) * L.B.f 1) := by
  have h := place_normalized_character w L hc
  rw [mixedOriginal_shift w L none (Or.inl rfl)]
  simp_rw [mixed_identity_inner w L]
  rw [mixed_fourier w L.ψ h (conductor_character w h).1]

theorem mixed_identity_integrable (hc : BallConductor (F:=F) w τ d) :
    Integrable (fun x : K × K =>
      τ x.1 * mixedOriginal w L (mixedMatrix x.2 none x.1 * rowScale L.Δ 1))
      ((ν).prod L.P.ν) := by
  have h := place_normalized_character w L hc
  have ha : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  let g := fun b : K => τ b * (1 * unitAverage w L.ψ (-(L.Δ⁻¹*b)))
  have hg : Integrable g ν := by
    apply Integrable.of_integral_ne_zero
    rw [mixedJacobian w (fun _ => d) L.Δ L.hd]
    simp only [g,inv_mul_cancel_left₀ ha,← L.hψ]
    rw [mixed_fourier w L.ψ h (conductor_character w h).1]
    have hz := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (pow_pos (zero_lt_one.trans hq) d)).ne') (by rw [mul_one]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hz.ne'))
  have hm := shell_mass w (placeModel w L)
  rw [place_torus_measure] at hm
  have hi : Integrable (unitIndicator w) L.P.ν :=
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have ht := ((L.H.inv L.Δ⁻¹ (inv_ne_zero ha)).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ((hg.mul_prod ht).mul_const (L.B.f 1)).congr (Filter.Eventually.of_forall ?_)
  rintro ⟨b,z⟩
  have e := mixedShift_identity z L.Δ (L.Δ⁻¹*b)
  rw [mul_inv_cancel_left₀ ha,div_eq_mul_inv,mul_comm z] at e
  simp only [g,Function.comp_apply,e,mixed_identity w L]
  ring

end QuadraticTwists.Hilbert.Hecke
