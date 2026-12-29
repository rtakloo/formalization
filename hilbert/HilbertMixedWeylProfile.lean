import HilbertMixedOldIntegral

/-! §23. Inversion of the torus variable changes the sign of
the shell index. Each reverse translate adds its conductor shift. -/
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

def mixedWeylSequence {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {h : X} {c : ℕ} (T : NewvectorTable X h c) (ε U : ℂ) (k : ℤ) : ℂ :=
  ε * (T.a (k+↑(c+0)) * U - oldFirst T * (T.a (k+↑(c+1)) * U) +
    oldSecond T * (T.a (k+↑(c+2)) * U))

theorem mixed_weyl_profile (σ : L.D.Ω) (u : K) {c : ℕ}
    (T : LevelTable w M R σ c) {ε : ℂ} (B : FrickeData w M R T ε)
    (hc : ∀ v, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      ∃ i, L.P.W σ (T.table.embed v) y = T.table.kir v 0 i)
    (k : ℤ) (z : K) (hz : ‖z‖ = q^k) :
    mixedWeylCoeff w L σ u z = mixedWeylSequence T.table ε (unitAverage w L.ψ (-u)) k := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  let φ := mixedUnip w L σ u
  have hr (j : ℕ) : mixedSample w M R (σ:=σ) φ (mixedReverse w M R T B j) z⁻¹ =
      T.table.a (k+↑(c+j)) * unitAverage w L.ψ (-u) := by
    have hn : ‖(B.a^(c+j))⁻¹ * z⁻¹‖ = q^(-(k+↑(c+j)) : ℤ) := by
      rw [norm_mul,norm_inv,norm_inv,norm_pow,B.norm,hz,zpow_neg,
        zpow_add₀ (zero_lt_one.trans hq).ne',zpow_natCast,mul_inv_rev]
    have h := mixed_old_profile w L σ u T B hc _ _ hn
    rw [neg_neg] at h
    rw [mixedReverse,mixed_sample_translate,Function.comp_apply]
    exact h
  rw [mixed_weyl_sample w L σ u B.a B.ne]
  change mixedSample w M R (σ:=σ) φ
    ((M).P.ρ σ (frickeAt w M R B.a B.ne 0) ((M).P.h σ)) z⁻¹ = _
  rw [mixed_flip_shell w M R T B,mixed_sample_smul]
  dsimp only
  rw [mixed_sample_linear,hr 0,hr 1,hr 2]
  rfl

end QuadraticTwists.Hilbert.Hecke
