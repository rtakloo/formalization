import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Support

/-! Section 6. Pass from the positive height ratio to the logarithmic
coordinate. The factor exp z is the Jacobian of this substitution. -/

namespace Manin

open MeasureTheory Set

variable {W : ℝ → ℂ}

theorem continuous_nil_exp (hW : ContinuousOn W (Ioi 0)) :
    Continuous (W ∘ Real.exp) :=
  hW.restrict.comp Real.expOrderIso.continuous

theorem compact_nil_exp (hk : HasCompactSupport (fun x : Ioi (0 : ℝ) => W x)) :
    HasCompactSupport (W ∘ Real.exp) :=
  hk.comp_homeomorph Real.expOrderIso.toHomeomorph

theorem continuous_nil_exp_weight (hW : ContinuousOn W (Ioi 0)) :
    Continuous (fun z => (Real.exp z : ℂ) * W (Real.exp z)) :=
  (Complex.continuous_ofReal.comp Real.continuous_exp).mul (continuous_nil_exp hW)

theorem compact_nil_exp_weight (hk : HasCompactSupport (fun x : Ioi (0 : ℝ) => W x)) :
    HasCompactSupport (fun z => (Real.exp z : ℂ) * W (Real.exp z)) :=
  (compact_nil_exp hk).mul_left (f := fun z => (Real.exp z : ℂ))

/-- The upper cutoff is positive even when the support lies entirely below one. -/
theorem exists_nil_exp_cutoff (hk : HasCompactSupport (fun x : Ioi (0 : ℝ) => W x)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z > R, W (Real.exp z) = 0 := by
  obtain ⟨C, hC⟩ := (compact_nil_exp hk).isCompact.exists_bound_of_continuousOn
    continuous_id.continuousOn
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun z hz => ?_⟩
  by_contra h
  have hmem : z ∈ tsupport (W ∘ Real.exp) :=
    subset_closure (show z ∈ Function.support (W ∘ Real.exp) from h)
  have hle : z ≤ C := (le_abs_self z).trans (by simpa only [id_eq, Real.norm_eq_abs] using hC z hmem)
  exact (not_le.mpr hz) (hle.trans (le_max_right _ _))

/-- Compact support in the open half-line gives genuine integrability of W there. -/
theorem integrableOn_nil_exp (hW : ContinuousOn W (Ioi 0))
    (hk : HasCompactSupport (fun x : Ioi (0 : ℝ) => W x)) :
    IntegrableOn W (Ioi 0) := by
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn W
  simp only [image_univ, Real.range_exp, integrableOn_univ,
    abs_of_pos (Real.exp_pos _), Complex.real_smul] at hi
  exact hi.mpr ((continuous_nil_exp_weight hW).integrable_of_hasCompactSupport
    (compact_nil_exp_weight hk))

/-- Exact change of variables in the smoothed main term. -/
theorem integral_nil_exp_weight (W : ℝ → ℂ) :
    (∫ z, (Real.exp z : ℂ) * W (Real.exp z)) = ∫ x in Ioi 0, W x := by
  simpa only [image_univ, Real.range_exp, setIntegral_univ,
    abs_of_pos (Real.exp_pos _), Complex.real_smul] using
    (integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn W).symm

end Manin
