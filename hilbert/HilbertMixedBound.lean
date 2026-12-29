import HilbertMixedCover
import HilbertConductorCharacter

/-! §25. The regular local integral at a good place. Its absolute
integral is the shell weight times the volume of the matrix support. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μ" => localHaar w.maximalIdeal

def mixedRegularGood (τ : K → ℂ) (t : K) (r : ℕ) (p : K × K) : ℂ :=
  τ p.2 * sphericalMatrix w r (mixedMatrix p.1 (some t) p.2)

theorem mixed_regular_measurable (t : K) (r : ℕ) :
    MeasurableSet {p : K × K | integralMatrix w (mixedMatrix p.1 (some t) p.2) r} := by
  have he : {p : K × K | integralMatrix w (mixedMatrix p.1 (some t) p.2) r} =
      ⋃ j : ℕ, {z : K | ‖z‖ = q^((r:ℝ)-2*j)} ×ˢ mixedBall w t r j := by
    ext p
    simp only [Set.mem_setOf_eq,mixed_regular_shell,Set.mem_iUnion,Set.mem_prod,mixedBall]
  rw [he]
  exact MeasurableSet.iUnion fun j =>
    (isClosed_eq continuous_norm continuous_const).measurableSet.prod (mixed_ball_measurable w t r j)

theorem mixed_regular_bound (ν : Measure K)
    (inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
    (mass : ν (unitShell w) = 1) (τ : K → ℂ) (hc : BallConductor (F:=F) w τ 0)
    (t : K) (r : ℕ) :
    Integrable (mixedRegularGood w τ t r) (ν.prod μ) ∧
    (∫ p, ‖mixedRegularGood w τ t r p‖ ∂(ν.prod μ)) ≤ 2*((r:ℝ)+1)*q^((r:ℝ)/2) := by
  let S := {p : K × K | integralMatrix w (mixedMatrix p.1 (some t) p.2) r}
  have hs : MeasurableSet S := mixed_regular_measurable w t r
  have hv := mixed_regular_volume w ν inv mass t r
  have hf : ((2*(r+1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (q^r) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  obtain ⟨ht,hu⟩ := conductor_character w hc
  have he (p : K × K) : ‖mixedRegularGood w τ t r p‖ =
      S.indicator (fun _ => shellWeight w r) p := by
    simp only [mixedRegularGood,norm_mul,hu,one_mul,sphericalMatrix,Set.indicator,S,Set.mem_setOf_eq]
    split <;> simp [Real.norm_eq_abs,abs_of_pos (shell_positive w r)]
  constructor
  · have hi : IntegrableOn (fun _ => shellWeight w r) S (ν.prod μ) :=
      integrableOn_const.mpr (Or.inr (hv.trans_lt hf))
    apply (hi.integrable_indicator hs).mono'
    · apply Measurable.aestronglyMeasurable
      exact (ht.measurable.comp measurable_snd).mul (Measurable.ite hs measurable_const measurable_const)
    exact Filter.Eventually.of_forall fun p => (he p).le
  simp_rw [he]
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,measureReal_def]
  refine (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hf.ne hv) (shell_positive w r).le).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (pow_pos hq _).le,
    shellWeight,mul_assoc,← Real.rpow_natCast,← Real.rpow_add hq]
  push_cast
  ring_nf

end QuadraticTwists.Hilbert.Hecke
