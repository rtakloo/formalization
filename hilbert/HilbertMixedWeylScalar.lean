import HilbertMixedShellInverse
import HilbertMixedIdentityIntegral

/-! §23. Return from the inverse coordinate to a(y) w n(u).
The shell argument also treats the extension at y = 0. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
set_option maxHeartbeats 900000


theorem mixed_average_at_zero (hc : BallConductor (F:=F) w τ d) :
    unitAverage w L.ψ 0 = 1 := by
  have h := place_normalized_character w L hc
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  have hn : (1:ℂ) - (↑(q⁻¹):ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)).ne'
  rw [unitAverage,shell_fourier w h (conductor_character w h).1,norm_zero,
    if_pos (by positivity),if_pos (by positivity),Complex.ofReal_inv,
    Complex.ofReal_sub,Complex.ofReal_one,inv_mul_cancel₀ hn]

theorem mixed_weyl_direct {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (D : LocalFamily w L.D L.ψ L.P L.h L.H label x)
  (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (D.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) (u : K) :
    Integrable (fun y => mixedOriginal w L (mixedMatrix y⁻¹ (some 0) u)) L.P.ν ∧
    (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ (some 0) u) ∂L.P.ν) =
      (∫ σ, (L.B.A σ:ℂ) * (labelSign (label σ).2:ℂ) ∂L.pl) * unitAverage w L.ψ (-u) := by
  let f := fun z => mixedOriginal w L (mixedMatrix z (some 0) u)
  have hr (k : ℤ) (z y : K) (hz : ‖z‖ = q^k) (hy : ‖y‖ = q^k) : f z = f y := by
    unfold f
    rw [(mixed_weyl_inversion w L u z).2,(mixed_weyl_inversion w L u y).2]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun σ => ?_
    dsimp only
    rw [mixed_weyl_profile w L σ u (D.table σ) (D.fricke σ) (D.compatible σ) k z hz,
      mixed_weyl_profile w L σ u (D.table σ) (D.fricke σ) (D.compatible σ) k y hy]
  have h := mixed_weyl_spectral w L D unram u
  have hi := mixed_shell_inverse w L f (by simp [f,mixedOriginal,mixedMatrix_det]) h.2.1 hr
  exact ⟨hi.1,hi.2.trans h.2.2⟩

theorem mixed_weyl_scalar {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (D : LocalFamily w L.D L.ψ L.P L.h L.H label x)
  (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (D.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) (hc : BallConductor (F:=F) w τ d) :
    Integrable (fun σ => (L.B.A σ:ℂ) * (labelSign (label σ).2:ℂ)) L.pl ∧
    Integrable (fun y => mixedOriginal w L (mixedMatrix y⁻¹ (some 0) 0)) L.P.ν ∧
    (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ (some 0) 0) ∂L.P.ν) =
      ∫ σ, (L.B.A σ:ℂ) * (labelSign (label σ).2:ℂ) ∂L.pl := by
  have hi := (mixed_weyl_spectral w L D unram 0).1
  have he := mixed_weyl_direct w L D unram 0
  simp only [neg_zero,mixed_average_at_zero w L hc,mul_one] at hi he
  exact ⟨hi,he⟩

end QuadraticTwists.Hilbert.Hecke
