import HilbertMixedWeylMass
import HilbertMixedUnitNorm

/-! §23. The actual Weyl sequence has a uniform absolute bound
and its signed sum equals the fixed-unipotent period. -/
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


theorem mixed_weyl_sum (σ : L.D.Ω) (u : K) {c : ℕ}
    (T : LevelTable w M R σ c) {ε : ℂ} (B : FrickeData w M R T ε)
    (hc : ∀ v, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      ∃ i, L.P.W σ (T.table.embed v) y = T.table.kir v 0 i)
    (unram : c = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      T.table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹)
    (special : c = 1 → T.table.b^2 = ((T.table.q:ℂ)⁻¹)^2) :
    let f := mixedWeylSequence T.table ε (unitAverage w L.ψ (-u))
    (Summable fun k => ‖f k‖) ∧ (∑' k, ‖f k‖) ≤ 4 * mixedDecayMass q ∧
      (∑' k, f k) = ε * unitAverage w L.ψ (-u) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨hs,hb⟩ := mixed_weyl_mass T.table (T.residue.symm ▸ hq)
    (by rw [T.residue]; exact unram) special ε B.sign (unitAverage w L.ψ (-u))
  rw [T.residue] at hb
  obtain ⟨hm,hd,hu⟩ := mixed_radial_shells w
  refine ⟨hs,hb.trans (mul_le_of_le_one_right ?_ (mixed_unit_norm w L σ u)),?_⟩
  · unfold mixedDecayMass
    apply mul_nonneg (by norm_num)
    exact tsum_nonneg (fun _ => by positivity)
  have e := mixed_shell_integral L.P.ν _ hm hd hu
    (mixed_radial_mass w L.P.ν L.H.inv (mixed_excluded_mass w L))
    (mixedWeylCoeff w L σ u) _ (by simp [mixedWeylCoeff])
    (fun k z hz => mixed_weyl_profile w L σ u T B hc k z hz) hs
  exact e.2.symm.trans (mixed_tempered_period w L σ u T B hc unram special).2

end QuadraticTwists.Hilbert.Hecke
