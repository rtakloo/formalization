import HilbertMixedOldIntegral
import HilbertSpectralInversion

/-! §23. Inversion and spectral integrability on each Weyl shell. -/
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


theorem mixed_weyl_inversion (u z : K) :
    Integrable (fun σ => (L.B.A σ:ℂ) * mixedWeylCoeff w L σ u z) L.pl ∧
    mixedOriginal w L (mixedMatrix z (some 0) u) =
      ∫ σ, (L.B.A σ:ℂ) * mixedWeylCoeff w L σ u z ∂L.pl := by
  by_cases hz : z ≠ 0
  · simp only [mixedOriginal,dif_pos (mixedMatrix_invertible z (some 0) u hz),
      originalAt,Function.comp_apply,mixedWeylCoeff,dif_pos hz]
    exact spectral_inversion L.D L.h L.pl L.H.unit L.hp L.B _
  simp [not_ne_iff.mp hz,mixedOriginal,mixedMatrix_det,mixedWeylCoeff]

include L in
theorem mixed_shell_rep (k : ℤ) : ∃ z : K, ‖z‖ = q^k := by
  have h := mixed_radial_mass w L.P.ν L.H.inv (mixed_excluded_mass w L) k
  change (mixedRadialShell w k).Nonempty
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at h
  exact zero_ne_one h

end QuadraticTwists.Hilbert.Hecke
