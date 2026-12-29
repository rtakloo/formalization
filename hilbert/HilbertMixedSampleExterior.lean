import HilbertMixedUnipSample
import HilbertMixedFlipPeriod

/-! §23. Exterior support via conductor fixedness and LocalFamily.compatible. -/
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
set_option maxHeartbeats 900000

local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

theorem mixed_old_translate (σ : L.D.Ω) {c : ℕ} (T : LevelTable w M R σ c)
    (j : ℕ) (z : K) (hz : z ≠ 0) (hn : ‖z‖ = q^j) :
    (M).P.ρ σ (torusAt w M R z hz) (oldVector T.table 0) = oldVector T.table j := by
  obtain ⟨a,ha,hq,he⟩ := T.translate j
  have hu : z/a ≠ 0 := div_ne_zero hz ha
  have h1 : ‖z/a‖ = 1 := by rw [norm_div,hn,← hq,div_self (norm_ne_zero_iff.mpr ha)]
  have hf : (M).P.ρ σ (torusAt w M R (z/a) hu) (oldVector T.table 0) =
      oldVector T.table 0 := by
    apply T.fixed ⟨diagAt w (z/a),by simp [diagAt,Matrix.det_fin_two,hu]⟩
    simp [levelRep,diagAt,Matrix.det_fin_two,h1]
  have hm : torusAt w M R z hz = torusAt w M R a ha * torusAt w M R (z/a) hu := by
    unfold torusAt
    rw [← (R).mul]
    apply congrArg (R).e
    apply congrArg (projAt w)
    apply Subtype.ext
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [diagAt,Matrix.mul_apply,Fin.sum_univ_two,mul_div_cancel₀ _ ha]
  rw [hm,(M).P.rep,hf,he]

theorem mixed_sample_exterior (σ : L.D.Ω) (u : K) {c : ℕ}
    (T : LevelTable w M R σ c)
    (hc : ∀ v, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      ∃ i, L.P.W σ (T.table.embed v) y = T.table.kir v 0 i)
    (j : ℕ) (hj : 0 < j) (z : K) (hn : ‖z‖ = q^j) :
    mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (oldVector T.table 0) z = 0 := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact (pow_pos (zero_lt_one.trans hq) j).ne')
  rw [mixedSample,dif_pos hz,mixed_old_translate w L σ T j z hz hn]
  change inner (𝕜:=ℂ) (L.h σ) (L.D.ρ σ (L.P.N u)⁻¹ (oldVector T.table j)) = _
  have hi : (L.P.N u)⁻¹ = L.P.N (-u) := by
    simpa only [neg_neg] using place_unip_inv w L (-u)
  rw [hi,L.P.iso,L.H.vector]
  refine (integral_congr_ae (g := fun _ => (0:ℂ)) ?_).trans (integral_zero _ _)
  filter_upwards [L.P.action σ (-u) (oldVector T.table j),hc (T.table.W j)] with y hy hv
  by_cases h : y ∈ unitShell w
  · obtain ⟨i,he⟩ := hv h
    change L.P.W σ (oldVector T.table j) y = _ at he
    rw [T.table.values,T.table.neg _ (by omega)] at he
    rw [hy,he]
    simp
  simp [unitIndicator,h]

end QuadraticTwists.Hilbert.Hecke
