import HilbertMixedOldProfile
import HilbertMixedTableMass
import HilbertMixedRadialIntegral
import HilbertMixedWeylPeriod

/-! §23. Absolute convergence for the reciprocal torus variable. -/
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


theorem mixed_tempered_period (σ : L.D.Ω) (u : K) {c : ℕ}
    (T : LevelTable w M R σ c) {ε : ℂ} (B : FrickeData w M R T ε)
    (hc : ∀ v, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      ∃ i, L.P.W σ (T.table.embed v) y = T.table.kir v 0 i)
    (unram : c = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      T.table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹)
    (special : c = 1 → T.table.b^2 = ((T.table.q:ℂ)⁻¹)^2) :
    Integrable (mixedWeylCoeff w L σ u) L.P.ν ∧
    (∫ z, mixedWeylCoeff w L σ u z ∂L.P.ν) = ε * unitAverage w L.ψ (-u) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hs := (mixed_table_mass T.table (T.residue.symm ▸ hq)
    (by rw [T.residue]; exact unram) special).1
  obtain ⟨hm,hd,hu⟩ := mixed_radial_shells w
  apply mixed_weyl_period w L σ u T B
  refine (mixed_shell_integral _ _ hm hd hu
    (mixed_radial_mass w _ (mixed_inv_dilation w L.P.ν L.H.inv)
      (mixed_inv_units w L.P.ν (mixed_excluded_mass w L)))
    _ (fun k => T.table.a (-k) * unitAverage w L.ψ (-u))
    (by simp [mixedSample]) (fun k z hz => mixed_old_profile w L σ u T B hc k z hz) ?_).1
  simp_rw [norm_mul]
  exact (hs.comp_injective (Equiv.neg ℤ).injective).mul_right _

end QuadraticTwists.Hilbert.Hecke
