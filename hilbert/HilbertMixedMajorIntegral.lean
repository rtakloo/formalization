import HilbertMixedExcluded
import HilbertMixedIdentityIntegral

/-! §25. Integrate each excluded-place majorant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

local notation "μ" => localHaar w.maximalIdeal

def mixedMeasure : Measure (K × K) :=
  L.P.ν.prod (differentScale (fun _ => d) w • μ)

theorem mixed_excluded_mass : L.P.ν (unitShell w) = 1 := by
  have hm := shell_mass w (placeModel w L)
  rw [place_torus_measure,integral_indicator (shell_meas w),setIntegral_const,
    Complex.real_smul,mul_one,← Complex.ofReal_one,Complex.ofReal_inj,measureReal_def] at hm
  exact (ENNReal.toReal_eq_one_iff _).mp hm

theorem mixed_major_integral (B : ℝ) (hB : 0 ≤ B) (t : K) (i : ℕ) :
    Integrable (mixedMajor w B t i) (mixedMeasure w L) ∧
    (∫ p, mixedMajor w B t i p ∂mixedMeasure w L) ≤
      ((2*(i+1) : ℕ) : ℝ) * q^i * B := by
  let S := {p : K × K | integralMatrix w (mixedMatrix p.1 (some t) p.2) i}
  have hs : MeasurableSet S := mixed_regular_measurable w t i
  have hv : mixedMeasure w L S ≤ ((2*(i+1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (q^i) := by
    refine le_trans ?_ (mixed_regular_volume w L.P.ν L.H.inv (mixed_excluded_mass w L) t i)
    unfold mixedMeasure
    rw [Measure.prod_apply hs, Measure.prod_apply hs]
    apply lintegral_mono
    intro x
    simp only [Measure.smul_apply,smul_eq_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (different_range (fun _ => d) w).2 (bot_le : 0 ≤ (μ (Prod.mk x ⁻¹' S)))
  have hf : ((2*(i+1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (q^i) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  constructor
  · have hi : IntegrableOn (fun _ => B) S (mixedMeasure w L) :=
      integrableOn_const.mpr (Or.inr (hv.trans_lt hf))
    exact hi.integrable_indicator hs
  rw [mixedMajor,integral_indicator hs,setIntegral_const,smul_eq_mul,measureReal_def]
  apply mul_le_mul_of_nonneg_right _ hB
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal
    (show 0 ≤ q^i by positivity)] using ENNReal.toReal_mono hf.ne hv

end QuadraticTwists.Hilbert.Hecke
