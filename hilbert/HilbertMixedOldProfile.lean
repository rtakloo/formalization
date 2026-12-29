import HilbertMixedSampleInterior
import HilbertMixedRadialShell

/-! §23. The shell index is the exponent of the norm, the
negative of the valuation used for the newvector table. -/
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

theorem mixed_old_profile (σ : L.D.Ω) (u : K) {c : ℕ}
    (T : LevelTable w M R σ c) {ε : ℂ} (B : FrickeData w M R T ε)
    (hc : ∀ v, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      ∃ i, L.P.W σ (T.table.embed v) y = T.table.kir v 0 i)
    (k : ℤ) (z : K) (hz : ‖z‖ = q^k) :
    mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (oldVector T.table 0) z =
      T.table.a (-k) * unitAverage w L.ψ (-u) := by
  rcases le_or_gt k 0 with hk|hk
  · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
    rw [hn]
    apply mixed_sample_interior w L σ u T B hc n z
    have hq : 1 < q := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    rw [hz,← zpow_natCast,← hn,← zpow_add₀ (zero_lt_one.trans hq).ne',add_neg_cancel,zpow_zero]
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le hk.le
  rw [T.table.neg (-k) (neg_neg_of_pos hk),zero_mul]
  rw [hj,zpow_natCast] at hz
  exact mixed_sample_exterior w L σ u T hc j (by omega) z hz

end QuadraticTwists.Hilbert.Hecke
