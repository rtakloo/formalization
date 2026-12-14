import QuadraticTwists.CubeEuler
import QuadraticTwists.ChebyshevRule
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The Sato–Tate measure on the local Hecke coordinate

The pushforward of (2/π) sin²(t) dt on [0,π] by t ↦ 2 cos(t)
has the normalized Chebyshev polynomials as an orthonormal family.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open MeasureTheory Real Filter Typical

def stCoord (t : ℝ) : Set.Icc (-2:ℝ) 2 :=
  ⟨2*cos t,by constructor <;> linarith [neg_one_le_cos t,cos_le_one t]⟩

def stWeight (t : ℝ) := 2*sin t ^ 2 / π

def satoTate : Measure (Set.Icc (-2:ℝ) 2) :=
  ((volume.restrict (Set.Ioc 0 π)).withDensity
    (fun t => ENNReal.ofReal (stWeight t))).map stCoord

theorem stCoord_continuous : Continuous stCoord :=
  (continuous_const.mul continuous_cos).subtype_mk _

theorem stWeight_continuous : Continuous stWeight := by unfold stWeight; fun_prop

theorem stWeight_nonneg (t : ℝ) : 0 ≤ stWeight t := by unfold stWeight; positivity

theorem satoTate_integral {g : Set.Icc (-2:ℝ) 2 → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂satoTate) = ∫ t in (0:ℝ)..π, stWeight t * g (stCoord t) := by
  rw [satoTate,integral_map stCoord_continuous.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul stWeight_continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),intervalIntegral.integral_of_le pi_pos.le]
  simp only [ENNReal.toReal_ofReal (stWeight_nonneg _),smul_eq_mul]

theorem st_cosine (r : ℤ) :
    (∫ t in (0:ℝ)..π, cos ((r:ℝ)*t)) = if r = 0 then π else 0 := by
  by_cases hr : r = 0
  · simp [hr,intervalIntegral.integral_const]
  have h : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  rw [if_neg hr,intervalIntegral.integral_comp_mul_left cos h,integral_cos,
    sin_int_mul_pi,mul_zero,sin_zero,sub_zero,smul_zero]

theorem st_product (m n : ℕ) (t : ℝ) :
    stWeight t * (U m (stCoord t).val * U n (stCoord t).val) =
      (cos (((m:ℤ)-n:ℤ)*t) - cos (((m:ℤ)+n+2:ℤ)*t)) / π := by
  change 2*sin t^2 / π * (U m (2*cos t) * U n (2*cos t)) = _
  rw [show 2*sin t^2 / π * (U m (2*cos t) * U n (2*cos t)) =
    (2 * (sin t * U m (2*cos t)) * (sin t * U n (2*cos t))) / π by ring,
    ChebyshevRule.sine_U,ChebyshevRule.sine_U]
  push_cast
  rw [show ((m:ℝ)-n)*t = (m+1)*t - (n+1)*t by ring,
    show ((m:ℝ)+n+2)*t = (m+1)*t + (n+1)*t by ring,cos_sub,cos_add]
  ring

theorem satoTate_ortho (m n : ℕ) :
    (∫ x, U m x.val * U n x.val ∂satoTate) = if m = n then (1:ℝ) else 0 := by
  have hi (r : ℤ) : IntervalIntegrable (fun t => cos ((r:ℝ)*t)) volume 0 π :=
    (continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  rw [satoTate_integral ((U_continuous m).mul (U_continuous n))]
  simp_rw [st_product]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hi _) (hi _),
    st_cosine,st_cosine,if_neg (by omega : (m:ℤ)+n+2 ≠ 0),sub_zero]
  by_cases h : m = n
  · rw [if_pos h,if_pos (by omega : (m:ℤ)-n = 0),div_self pi_pos.ne']
  · rw [if_neg h,if_neg (by omega : (m:ℤ)-n ≠ 0),zero_div]

theorem satoTate_probability : IsProbabilityMeasure satoTate := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [U,integral_const,Measure.real_def] using satoTate_ortho 0 0

/-- The weighted moment for the explicit Sato–Tate measure. -/
theorem satoTate_density {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∫ x, U k x.val * densityAt p x.val ∂satoTate) =
      if Even k then 1 / (Real.sqrt p)^k else 0 := by
  letI := satoTate_probability
  exact density_integral satoTate satoTate_ortho hp k

theorem satoTate_density_mass {p : ℕ} (hp : p.Prime) :
    (∫ x, densityAt p x.val ∂satoTate) = 1 := by
  simpa [U] using satoTate_density hp 0

end QuadraticTwists.Arithmetic.Transfer
