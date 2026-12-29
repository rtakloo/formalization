import HilbertMixedWeightedExchange
import HilbertMixedWeylSum
import HilbertLocalFamily

/-! §23. The fixed-u period of the original test on the Weyl cell.
Only the weighted shell values need spectral measurability. -/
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
set_option maxHeartbeats 150000


theorem mixed_weyl_spectral {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (D : LocalFamily w L.D L.ψ L.P L.h L.H label x)
  (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (D.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) (u : K) :
    Integrable (fun σ => (L.B.A σ:ℂ) *
      ((labelSign (label σ).2:ℂ) * unitAverage w L.ψ (-u))) L.pl ∧
    Integrable (fun z => mixedOriginal w L (mixedMatrix z (some 0) u)) L.P.ν ∧
    (∫ z, mixedOriginal w L (mixedMatrix z (some 0) u) ∂L.P.ν) =
      (∫ σ, (L.B.A σ:ℂ) * (labelSign (label σ).2:ℂ) ∂L.pl) * unitAverage w L.ψ (-u) := by
  let A := fun σ => (L.B.A σ:ℂ)
  let f := fun σ => mixedWeylSequence (D.table σ).table
    (labelSign (label σ).2:ℂ) (unitAverage w L.ψ (-u))
  have hp (k : ℤ) (z : K) (hz : ‖z‖ = q^k) :
      Integrable (fun σ => A σ * f σ k) L.pl ∧
      mixedOriginal w L (mixedMatrix z (some 0) u) = ∫ σ, A σ * f σ k ∂L.pl := by
    have he (σ) : mixedWeylCoeff w L σ u z = f σ k :=
      mixed_weyl_profile w L σ u (D.table σ) (D.fricke σ) (D.compatible σ) k z hz
    have h := mixed_weyl_inversion w L u z
    have heq : (fun σ => (L.B.A σ:ℂ) * mixedWeylCoeff w L σ u z) =
        (fun σ => A σ * f σ k) := funext fun σ => congrArg (A σ * ·) (he σ)
    rw [heq] at h
    exact h
  have hi (k : ℤ) : Integrable (fun σ => A σ * f σ k) L.pl := by
    obtain ⟨z,hz⟩ := mixed_shell_rep w L k
    exact (hp k z hz).1
  have hs (σ) := mixed_weyl_sum w L σ u (D.table σ) (D.fricke σ)
    (D.compatible σ) (unram σ) (D.special σ)
  have hw := mixed_weighted_exchange L.pl A f (4 * mixedDecayMass q)
    (spectral_integrable L.D L.h L.pl L.H.unit L.hp L.B).1 hi
    (fun σ => (hs σ).1) (fun σ => (hs σ).2.1)
  have ht (σ) : (∑' k, f σ k) = (labelSign (label σ).2:ℂ) * unitAverage w L.ψ (-u) :=
    (hs σ).2.2
  have ht' : (fun σ => A σ * ∑' k, f σ k) = (fun σ => A σ *
      ((labelSign (label σ).2:ℂ) * unitAverage w L.ψ (-u))) :=
    funext fun σ => congrArg (A σ * ·) (ht σ)
  rw [ht'] at hw
  have hm := mixed_radial_shells w
  have hg := mixed_shell_integral L.P.ν (mixedRadialShell w) hm.1 hm.2.1 hm.2.2
    (mixed_radial_mass w L.P.ν L.H.inv (mixed_excluded_mass w L))
    (fun z => mixedOriginal w L (mixedMatrix z (some 0) u))
    (fun k => ∫ σ, A σ * f σ k ∂L.pl)
    (by simp [mixedOriginal,mixedMatrix_det]) (fun k z hz => (hp k z hz).2) hw.1
  constructor
  · exact hw.2.1
  constructor
  · exact hg.1
  rw [hg.2,hw.2.2,← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ => (mul_assoc _ _ _).symm)

end QuadraticTwists.Hilbert.Hecke
