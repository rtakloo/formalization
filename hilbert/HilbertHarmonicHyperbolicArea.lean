import HilbertHarmonicGammaNormalizer
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-! §22, line 5090. Hyperbolic area and the real Jacobian of the level action. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix MeasureTheory Set Filter
open scoped Classical ENNReal
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "U" => (setOf (fun z : ℂ => 0 < Complex.im z))
set_option maxHeartbeats 4000000

def harmonicAreaDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((z.im^2)⁻¹)

def harmonicHyperbolicArea : Measure ℂ :=
  ((volume : Measure ℂ).withDensity harmonicAreaDensity).restrict U

theorem harmonic_area_positive : ∀ᵐ z ∂harmonicHyperbolicArea, 0 < z.im :=
  ae_restrict_mem (μ := ((volume : Measure ℂ).withDensity harmonicAreaDensity)) (show MeasurableSet U from measurableSet_lt measurable_const Complex.measurable_im)

def harmonicMobiusDerivative (A : Mat) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight
    ((A.det:ℂ) / ((A 1 0:ℂ)*z + A 1 1)^2)).restrictScalars ℝ

theorem harmonic_mobius_derivative (A : Mat) (det : 0 < A.det) (z : ℂ) (hz : 0 < z.im) :
    HasFDerivAt (harmonicMobius A) (harmonicMobiusDerivative A z) z := by
  have ne := (harmonic_gamma_positive A det z hz).1
  have h : HasDerivAt (harmonicMobius A) ((A.det:ℂ) / ((A 1 0:ℂ)*z + A 1 1)^2) z := by
    have top := ((hasDerivAt_id' z).const_mul (A 0 0:ℂ)).add_const (A 0 1:ℂ)
    have bot := ((hasDerivAt_id' z).const_mul (A 1 0:ℂ)).add_const (A 1 1:ℂ)
    convert top.div bot ne using 1
    rw [det_fin_two]
    push_cast
    ring
  exact h.hasFDerivAt.restrictScalars ℝ

theorem harmonic_mobius_jacobian (A : Mat) (z : ℂ) :
    (harmonicMobiusDerivative A z).det = (A.det:ℝ)^2 / ‖(A 1 0:ℂ)*z + A 1 1‖^4 := by
  let t := (A.det:ℂ) / ((A 1 0:ℂ)*z + A 1 1)^2
  have h : (harmonicMobiusDerivative A z).toLinearMap = Algebra.lmul ℝ ℂ t := by
    apply LinearMap.ext
    intro w
    change w * t = t * w
    exact mul_comm _ _
  rw [ContinuousLinearMap.det,h,← Algebra.norm_apply,Algebra.norm_complex_apply]
  unfold t
  rw [Complex.normSq_div,Complex.normSq_intCast,map_pow,Complex.normSq_eq_norm_sq]
  ring

theorem harmonic_area_change (A : Mat) (det : 0 < A.det) (z : ℂ) (hz : 0 < z.im) :
    ENNReal.ofReal |(harmonicMobiusDerivative A z).det| *
      harmonicAreaDensity (harmonicGammaMap A z) = harmonicAreaDensity z := by
  let v := (A 1 0:ℂ)*z + A 1 1
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr (harmonic_gamma_positive A det z hz).1
  have hd : (0:ℝ) < A.det := by exact_mod_cast det
  have height : (harmonicGammaMap A z).im = (A.det:ℝ)*z.im / ‖v‖^2 := by
    rw [harmonicGammaMap,if_pos hz,harmonicMobius,Complex.div_im,← sub_div,
      ← Complex.normSq_eq_norm_sq]
    congr 1
    simp [det_fin_two]
    ring
  unfold harmonicAreaDensity
  rw [height,harmonic_mobius_jacobian,abs_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  change (A.det:ℝ)^2 / ‖v‖^4 * (((A.det:ℝ)*z.im / ‖v‖^2)^2)⁻¹ = _
  field_simp
  ring

theorem harmonic_area_preserving (A : Mat) (det : 0 < A.det) :
    MeasurePreserving (harmonicGammaMap A) harmonicHyperbolicArea harmonicHyperbolicArea := by
  have hm := harmonic_gamma_map_measurable A
  refine ⟨hm,?_⟩
  ext t ht
  have hu : MeasurableSet U := measurableSet_lt measurable_const Complex.measurable_im
  let s := harmonicGammaMap A ⁻¹' t ∩ U
  have hs : MeasurableSet s := (hm ht).inter hu
  have image : harmonicGammaMap A '' s = t ∩ U := by
    ext y
    constructor
    · rintro ⟨z,⟨h,hz⟩,rfl⟩
      refine ⟨h,?_⟩
      change 0 < z.im at hz
      rw [harmonicGammaMap,if_pos hz]
      exact (harmonic_gamma_positive A det z hz).2
    rintro ⟨hy,pos⟩
    have inv := (harmonic_gamma_positive_inverse A det).2 y
    refine ⟨harmonicGammaMap (adjugate A) y,⟨?_,?_⟩,inv⟩
    · exact show harmonicGammaMap A (harmonicGammaMap (adjugate A) y) ∈ t from inv.symm ▸ hy
    change 0 < y.im at pos
    rw [harmonicGammaMap,if_pos pos]
    exact (harmonic_gamma_positive _ (by rw [det_adjugate]; exact pow_pos det _) y pos).2
  have deriv : ∀ z ∈ s, HasFDerivWithinAt (harmonicGammaMap A) (harmonicMobiusDerivative A z) s z := by
    intro z hz
    exact (harmonic_mobius_derivative A det z hz.2).hasFDerivWithinAt.congr
      (fun w hw => if_pos hw.2) (if_pos hz.2)
  rw [Measure.map_apply hm ht,harmonicHyperbolicArea,Measure.restrict_apply (hm ht),
    Measure.restrict_apply ht,withDensity_apply _ hs,withDensity_apply _ (ht.inter hu),← image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs deriv
      (harmonic_gamma_positive_inverse A det).1.injective.injOn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  exact (harmonic_area_change A det z hz.2).symm

theorem harmonic_area_invariant (N : ℕ) :
    SMulInvariantMeasure (harmonicGamma N) ℂ harmonicHyperbolicArea := by
  constructor
  intro g s hs
  obtain ⟨A,ha,_,act⟩ := g.property
  have h := harmonic_area_preserving A (by rw [ha]; exact one_pos)
  have eq : (fun z : ℂ => g • z) = harmonicGammaMap A := funext act
  rw [eq,← Measure.map_apply h.measurable hs,h.map_eq]

end QuadraticTwists.Hilbert.Hecke
