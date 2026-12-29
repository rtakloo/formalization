import HilbertHarmonicPolarPatch
import HilbertTraceUnimodular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# §24, v1 line 5518. The angular factor in polar integration

The projective rotation has period π because the half turn is scalar.
Translate an interval of that length in either orientation without
changing the Bochner integral. Right translation in the group preserves
the given Haar measure by projective reversal.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Set Real MeasureTheory
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 600000

theorem harmonic_real_right (μ : Measure RealPGL) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  letI : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  exact reversing_unimodular μ real_involutions

/-- The two-sided translations of the polar averaging argument
preserve the original Haar scale, including for inverse parameters. -/
theorem harmonic_real_translate (μ : Measure RealPGL) [μ.IsHaarMeasure] (a b : RealPGL) :
    MeasurePreserving (fun g => a * g * b) μ μ ∧
      MeasurableEmbedding (fun g => a * g * b) := by
  letI := harmonic_real_right μ
  refine ⟨(measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ a),?_⟩
  exact ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight b)).isClosedEmbedding.measurableEmbedding

local notation "R" => (fun θ => realClass (klRotation θ))

theorem harmonic_rotation_add (β θ : ℝ) :
    R β * R θ = R (β + θ) := by
  rw [← map_mul]
  apply congrArg realClass
  apply Units.ext
  change klRotationMat β * klRotationMat θ = klRotationMat (β+θ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [klRotationMat,Matrix.mul_apply,Fin.sum_univ_two,cos_add,sin_add] <;> ring

theorem harmonic_rotation_sub (β θ : ℝ) :
    R β * (R θ)⁻¹ = R (β - θ) := by
  rw [mul_inv_eq_iff_eq_mul,harmonic_rotation_add,sub_add_cancel]

theorem harmonic_rotation_pi : R π = 1 := by
  change QuotientGroup.mk (klRotation π) = (1 : RealPGL)
  rw [QuotientGroup.eq_one_iff]
  refine ⟨(-1 : ℝˣ),?_⟩
  change klRotationMat π = ((-1 : ℝˣ) : ℝ) • (1 : RealMat)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [klRotationMat,Matrix.one_apply]

theorem harmonic_rotation_periodic : Function.Periodic R π := by
  intro θ
  rw [← harmonic_rotation_add,harmonic_rotation_pi,mul_one]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem harmonic_real_translate_integral (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (f : RealPGL → X) (a b : RealPGL) :
    (∫ g, f (a * g * b) ∂μ) = ∫ g, f g ∂μ := by
  obtain ⟨hp,he⟩ := harmonic_real_translate μ a b
  exact hp.integral_comp he f

theorem harmonic_polar_angular (f : RealPGL → X) (a : RealPGL) (t : ℝ) :
    (∫ θ in t..t + π, f (a * R θ)) =
      ∫ θ in Ioo (-(π/2)) (π/2), f (a * R θ) := by
  have hp : Function.Periodic (fun θ => f (a * R θ)) π := by
    intro θ
    exact congrArg (fun x => f (a*x)) (harmonic_rotation_periodic θ)
  have h : -(π/2) ≤ π/2 := by linarith [pi_pos]
  rw [hp.intervalIntegral_add_eq t (-(π/2)),show -(π/2) + π = π/2 by ring,
    intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]

theorem harmonic_polar_period (f : RealPGL → X) (a : RealPGL) (β : ℝ) :
    (∫ θ in Ioo (-(π/2)) (π/2), f (a * R β * R θ)) =
      ∫ θ in Ioo (-(π/2)) (π/2), f (a * R θ) := by
  have h : -(π/2) ≤ π/2 := by linarith [pi_pos]
  simp_rw [mul_assoc,harmonic_rotation_add]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_add_left (fun θ => f (a * R θ)) β,
    show β + π/2 = β + -(π/2) + π by ring]
  exact harmonic_polar_angular f a _

theorem harmonic_polar_period_inv (f : RealPGL → X) (a : RealPGL) (β : ℝ) :
    (∫ θ in Ioo (-(π/2)) (π/2), f (a * R β * (R θ)⁻¹)) =
      ∫ θ in Ioo (-(π/2)) (π/2), f (a * R θ) := by
  have h : -(π/2) ≤ π/2 := by linarith [pi_pos]
  simp_rw [mul_assoc,harmonic_rotation_sub]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_sub_left (fun θ => f (a * R θ)) β,
    show β - -(π/2) = β - π/2 + π by ring]
  exact harmonic_polar_angular f a _

end QuadraticTwists.Hilbert.Hecke
