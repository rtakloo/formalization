import HilbertTTRealCoordinates
import HilbertTTRealMoments
import HilbertRealPairing
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! §24, lines 5474–5487. One normalization of Haar measure on
real PGL(2) gives all the formal degrees simultaneously. The
coefficient convention is the one used in HilbertRealCoefficient,
following Knightly–Li §3.2 and (16). The calibration uses positivity
at the identity and both differentiated translation identities. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex
open scoped Classical ENNReal NNReal ComplexConjugate InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1500000

theorem degree_second_pos (μ : Measure RealPGL) [μ.IsHaarMeasure] :
    0 < ∫ g, degreeR g ^ 2 ∂μ := by
  exact integral_pos_of_integrable_nonneg_nonzero (x:=1)
    (degreeR_cont.pow 2) (degreeR_integrable μ 2 le_rfl)
    (fun g => sq_nonneg (degreeR g)) (by simp [degreeR_one])

def degreeHaar : Measure RealPGL :=
  ENNReal.ofReal (4 * Real.pi / ∫ g, degreeR g ^ 2 ∂(Measure.haar : Measure RealPGL)) •
    (Measure.haar : Measure RealPGL)

theorem degreeHaar_haar : degreeHaar.IsHaarMeasure := by
  have h := degree_second_pos (Measure.haar : Measure RealPGL)
  exact Measure.IsHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top

attribute [local instance] degreeHaar_haar

theorem degreeHaar_second : (∫ g, degreeR g ^ 2 ∂degreeHaar) = 4 * Real.pi := by
  have h := degree_second_pos (Measure.haar : Measure RealPGL)
  rw [degreeHaar,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    div_mul_cancel₀ _ h.ne']

theorem degreeHaar_unique (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (h : (∫ g, degreeR g ^ 2 ∂μ) = 4 * Real.pi) : μ = degreeHaar := by
  let c := Measure.haarScalarFactor μ degreeHaar
  have he : μ = c • degreeHaar := Measure.isMulLeftInvariant_eq_smul _ _
  have hh : (∫ g, degreeR g ^ 2 ∂(c • degreeHaar)) = 4 * Real.pi := he ▸ h
  rw [integral_smul_nnreal_measure,degreeHaar_second] at hh
  change (c:ℝ) * (4 * Real.pi) = 4 * Real.pi at hh
  have hc : c = 1 := by
    apply NNReal.eq
    exact mul_right_cancel₀ (by positivity : (4:ℝ)*Real.pi ≠ 0) (hh.trans (one_mul _).symm)
  rw [he,hc,one_smul]


theorem degreeHaar_moments (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (k : ℕ) (hk : 2 ≤ k) :
    (∫ g, degreeR g ^ k ∂μ) = (∫ g, degreeR g ^ 2 ∂μ) / ((k:ℝ)-1) := by
  refine degree_moments (R:=degreeR) (X:=degreeX)
    degreeR_cont.measurable (fun b => (degreeX_cont b).measurable)
    degreeR_bounds degreeX_bounds degreeX_relation (degreeR_integrable μ 2 le_rfl) ?_ k hk
  intro j hj b t ht
  exact degree_translate_integral μ j (by omega) b t (by linarith)

theorem degreeHaar_value (k : ℕ) (hk : 2 ≤ k) :
    (∫ g, degreeR g ^ k ∂degreeHaar) = 4*Real.pi / ((k:ℝ)-1) := by
  rw [degreeHaar_moments degreeHaar k hk,degreeHaar_second]

theorem degreeHaar_projector (n : ℕ) (hn : 3 ≤ n) (ev : Even (n+1)) :
    Integrable (fun g => ‖realTestPGL n ev g‖^2) degreeHaar ∧
    (∫ g, ‖realTestPGL n ev g‖^2 ∂degreeHaar) = realDegree n := by
  simp_rw [degreeR_test]
  refine ⟨(degreeR_integrable degreeHaar (n+1) (by omega)).const_mul _,?_⟩
  rw [integral_const_mul,degreeHaar_value _ (by omega),Nat.cast_succ,add_sub_cancel_right,
    realDegree]
  have hp : 0 < n := by omega
  field_simp
  ring

section Coefficient
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}
    (pos : ∀ g : RealMatˣ, 0 < g.val.det →
      lowestCoeff ρ v (realClass g) =
        (g.val.det:ℂ)^((n+1)/2) * (-2*I)^(n+1) / (conj (realDen g.val))^(n+1))
    (neg : ∀ g : RealMatˣ, g.val.det < 0 → lowestCoeff ρ v (realClass g) = 0)

include pos neg in
theorem degree_coeff_sq (ev : Even (n+1)) (x : RealPGL) :
    ‖lowestCoeff ρ v x‖^2 = degreeR x^(n+1) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change ‖lowestCoeff ρ v (realClass g)‖^2 = degreeR (realClass g)^(n+1)
  rw [degreeR_lift]
  rcases lt_or_gt_of_ne (real_det_ne g) with h|h
  · simp [neg g h,max_eq_right h.le]
  rw [pos g h,← sqrt_det_weight ev h, max_eq_left h.le]
  simp only [norm_div,norm_pow,norm_mul,norm_neg,norm_conj,norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← mul_pow, ← div_pow,← pow_mul,mul_comm (n+1) 2,pow_mul,div_pow,mul_pow,
    Real.sq_sqrt h.le,realDen_sq,degreeD,abs_of_pos h]
  norm_num [mul_comm]

include pos neg in
theorem degree_coeff_iff (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (hn : 3 ≤ n) (ev : Even (n+1)) (hv : ‖v‖ = 1) :
    ((∫ g, ‖lowestCoeff ρ v g‖^2 ∂μ) = ‖v‖^4 / realDegree n) ↔ μ = degreeHaar := by
  simp_rw [degree_coeff_sq pos neg ev]
  rw [degreeHaar_moments μ _ (by omega),Nat.cast_succ,add_sub_cancel_right,
    hv,one_pow,realDegree,one_div,inv_div]
  have hp : 0 < n := by omega
  rw [div_left_inj' (by positivity : (n:ℝ) ≠ 0)]
  exact ⟨degreeHaar_unique μ,fun h => h.symm ▸ degreeHaar_second⟩

include pos neg in
theorem degree_lowest_input (hn : 3 ≤ n) (ev : Even (n+1))
    (rep : ∀ g h u, ρ (g*h) u = ρ g (ρ h u))
    (cont : ∀ u, Continuous (fun g => ρ g u))
    (unit : ‖v‖ = 1) : LowestInput degreeHaar n ρ v :=
  ⟨degreeHaar_haar,hn,ev,rep,cont,unit,pos,neg,
    (degree_coeff_iff pos neg degreeHaar hn ev unit).mpr rfl⟩

theorem degree_lowest_unique {μ : Measure RealPGL} (H : LowestInput μ n ρ v) :
    μ = degreeHaar := by
  letI := H.haar
  exact (degree_coeff_iff H.pos H.neg μ H.weight H.even H.unit).mp H.orth

end Coefficient
end QuadraticTwists.Hilbert.Hecke

