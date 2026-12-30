import Manin.Kernel

/-! Lemma 3.3, Step 2. Weighted point masses act by translations on
bounded continuous tests. Powers give the individual geometric terms. -/

namespace Manin

open MeasureTheory
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

/-- The kernel supported at w with complex mass z. -/
noncomputable def atomShift (w : W) (z : ℂ) : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) :=
  boxOperator (μ := Measure.dirac ()) (u := fun _ => w) (χ := fun _ => z)
    measurable_const (integrable_const z)

theorem atomShift_apply (w : W) (z : ℂ) (F : W →ᵇ ℂ) (t : W) :
    atomShift w z F t = z * F (t - w) := by
  simp [atomShift, boxOperator_apply]

theorem hasKernel_atomShift (w : W) (z : ℂ) : HasKernel (atomShift w z) :=
  hasKernel_boxOperator _ measurable_const _

theorem norm_atomShift_le (w : W) (z : ℂ) : ‖atomShift w z‖ ≤ ‖z‖ := by
  unfold atomShift
  exact (norm_boxOperator_le _ _).trans_eq (by simp)

theorem atomShift_mass (w : W) (z : ℂ) : atomShift w z 1 0 = z := by
  simp [atomShift_apply]

theorem atomShift_mul (w v : W) (z r : ℂ) :
    atomShift w z * atomShift v r = atomShift (w + v) (z * r) := by
  ext F t
  change atomShift w z (atomShift v r F) t = _
  rw [atomShift_apply, atomShift_apply, atomShift_apply, mul_assoc, sub_add_eq_sub_sub]

theorem atomShift_pow (w : W) (z : ℂ) (k : ℕ) :
    atomShift w z ^ k = atomShift (k • w) (z ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_smul, pow_zero]
    ext F t
    change F t = _
    rw [atomShift_apply, sub_zero, one_mul]
  | succ k ih => rw [pow_succ, ih, atomShift_mul, succ_nsmul, pow_succ]

end Manin
