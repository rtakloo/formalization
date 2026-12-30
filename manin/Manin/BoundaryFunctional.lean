import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §3, Proposition 3.1. The proposed limiting boundary integral is a
continuous linear functional of the adelic test for every bounded phase. -/

namespace Manin

open MeasureTheory Filter

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] (ω : Measure A) [IsFiniteMeasure ω]
    {e : A → ℂ} (he : Measurable e) (hn : ∀ a, ‖e a‖ ≤ 1) (c : ℂ)

include he hn in
theorem integrable_boundary_test (f : C(A, ℂ)) : Integrable (fun a => f a * e a) ω := by
  refine (integrable_const ‖f‖).mono' (f.continuous.measurable.mul he).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hn a)).trans (f.norm_coe_le_norm a)

include hn in
omit [OpensMeasurableSpace A] in
theorem norm_boundary_integral_le (f : C(A, ℂ)) :
    ‖(∫ a, f a * e a ∂ω) * c‖ ≤ ω.real Set.univ * ‖c‖ * ‖f‖ := by
  rw [norm_mul, mul_comm _ ‖f‖, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun a => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hn a)).trans (f.norm_coe_le_norm a)

/-- The scalar c incorporates the height integral and the other constants. -/
noncomputable def boundaryFunctional : C(A, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (∫ a, f a * e a ∂ω) * c
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, add_mul,
          integral_add (integrable_boundary_test ω he hn f) (integrable_boundary_test ω he hn g)]
      map_smul' := by
        intro z f
        change (∫ a, z * f a * e a ∂ω) * c = z * ((∫ a, f a * e a ∂ω) * c)
        simp only [mul_assoc, integral_const_mul] }
    (ω.real Set.univ * ‖c‖) (norm_boundary_integral_le ω hn c)

theorem boundaryFunctional_apply (f : C(A, ℂ)) :
    boundaryFunctional ω he hn c f = (∫ a, f a * e a ∂ω) * c := rfl

theorem norm_boundaryFunctional_le :
    ‖boundaryFunctional ω he hn c‖ ≤ ω.real Set.univ * ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg measureReal_nonneg (norm_nonneg _))
    (norm_boundary_integral_le ω hn c)

/-- The boundary term with constant phase one. -/
noncomputable abbrev untwistedBoundaryFunctional : C(A, ℂ) →L[ℂ] ℂ :=
  boundaryFunctional ω (e := fun _ => 1) measurable_const (fun _ => (norm_one (α := ℂ)).le) c

theorem untwistedBoundaryFunctional_apply (f : C(A, ℂ)) :
    untwistedBoundaryFunctional ω c f = (∫ a, f a ∂ω) * c := by
  simp only [untwistedBoundaryFunctional, boundaryFunctional_apply, mul_one]

theorem boundaryFunctional_zero :
    boundaryFunctional ω (e := fun _ => 0) measurable_const (fun _ => by simp) c = 0 := by
  ext f
  simp [boundaryFunctional_apply]

theorem boundaryFunctional_zero_scalar : boundaryFunctional ω he hn 0 = 0 := by
  ext f
  simp [boundaryFunctional_apply]

end Manin
