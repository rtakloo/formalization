import HilbertSpectralTest
import HilbertAmbientDual

/-! §§23–25. Install a realized spectral test in the trace-character
model. This is the inverse of the normalized model transport and
uses the actual Plancherel measure on the given tempered family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)
  (h : ∀ σ, D.X σ) (H : AmbientModel w D ψ P h)
  [MeasurableSpace D.Ω] (pl : Measure D.Ω) (hp : PlancherelLaw D pl)
  (B : SpectralTest D h)
  {d : ℕ} (τ : fieldAt w → ℂ) (Δ : fieldAt w) (hd : ‖Δ‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^d)
  (hψ : ∀ x, ψ x = τ (Δ*x))

set_option maxHeartbeats 240000 in
def traceModel : KirillovModel (F:=F) w τ d := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hΔ : Δ ≠ 0 := norm_pos_iff.mp (hd.symm ▸ (pow_pos hq d))
  let c := Real.sqrt (q^d)
  have hc : 0 < c := Real.sqrt_pos.mpr (pow_pos hq d)
  refine {
    P := spectralModel D h pl H.unit hp B
    iA := by exact (spectral_integrable D h pl H.unit hp B).1
    Δ := Δ
    delta := hd
    N := P.N
    W := fun σ v => normalizedKirillov c⁻¹ Δ⁻¹ (P.W σ v)
    ν := ENNReal.ofReal c⁻¹ • P.ν
    inv := fun a ha => (H.inv a ha).smul_measure (ENNReal.ofReal c⁻¹)
    density := ?_
    isometry := ?_
    vector := ?_
    action := ?_ }
  · rw [Measure.restrict_smul,H.density,smul_smul,← ENNReal.ofReal_mul (inv_pos.mpr hc).le]
  · intro σ a b
    exact (P.iso σ a b).trans (kirillov_transport (inv_pos.mpr hc) (inv_ne_zero hΔ) P.ν
      (H.inv _ (inv_ne_zero hΔ)) _ _).symm
  · intro σ
    funext y
    change normalizedKirillov c Δ (normalizedKirillov c⁻¹ Δ⁻¹ (P.W σ (h σ))) y =
      (unitShell w).indicator (fun _ => (1:ℂ)) y
    rw [normalizedKirillov,normalizedKirillov,H.vector,inv_mul_cancel_left₀ hΔ,inv_inv,
      ← mul_assoc,← Complex.ofReal_mul,Real.sqrt_inv,inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne',
      Complex.ofReal_one,one_mul]
    rfl
  intro σ b y
  change normalizedKirillov c⁻¹ Δ⁻¹ (P.W σ (D.ρ σ (P.N b)⁻¹ (h σ))) y =
    τ (-b*y) * normalizedKirillov c⁻¹ Δ⁻¹ (P.W σ (h σ)) y
  rw [normalizedKirillov,normalizedKirillov,H.action,hψ,mul_left_comm Δ,
    mul_inv_cancel_left₀ hΔ,mul_left_comm]

end QuadraticTwists.Hilbert.Hecke
