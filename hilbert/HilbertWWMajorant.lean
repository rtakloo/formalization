import HilbertWWDenominator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! §25 WW09. Two affine Cauchy densities integrate to π².
The center and scale of the second depend on the first variable. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

theorem cauchy_mass {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (density a c) ∧ (∫ y, density a c y) = π := by
  let f := fun y : ℝ => (1+y^2)⁻¹
  have hi := (integrable_comp_mul_left_iff f ha.ne').mpr integrable_inv_one_add_sq
  refine ⟨(hi.comp_add_right c).const_mul a,?_⟩
  change (∫ y, a * f (a*(y+c))) = π
  rw [integral_const_mul,integral_add_right_eq_self (fun x => f (a*x)) c,
    Measure.integral_comp_mul_left f a,abs_of_pos (inv_pos.mpr ha),smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  exact integral_univ_inv_one_add_sq

def rawWW (k : ℕ) (r : ℝ) (z : ℝ × ℝ) :=
  (r:ℂ)^k * (charOne z.2 * charOne z.1 / denom r z.1 z.2 ^ k)

theorem char_norm (x : ℝ) : ‖charOne x‖ = 1 := by
  simp [charOne,freq,Complex.norm_exp]

theorem raw_cont {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 4 ≤ k) :
    Continuous (rawWW k r) := by
  have h (z : ℝ × ℝ) : denom r z.1 z.2 ^ k ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (denom_bound hr _ _ hk).1)
  apply continuous_const.mul
  apply Continuous.div
  · unfold charOne
    fun_prop
  · unfold denom line
    fun_prop
  exact h

theorem inner_mass {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 4 ≤ k) (x : ℝ) :
    Integrable (fun y => rawWW k r (x,y)) ∧
    (∫ y, ‖rawWW k r (x,y)‖) ≤ r^4/(1+x^2+r^2)^2 * π := by
  let A := 1+x^2
  let B := A+r^2
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨hi,he⟩ := cauchy_mass (div_pos ha hb) (-(r^2*x/A))
  have h (y : ℝ) : ‖rawWW k r (x,y)‖ ≤ r^4/B^2 * density (A/B) (-(r^2*x/A)) y := by
    rw [rawWW,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      norm_div,norm_mul,char_norm,char_norm,one_mul,norm_pow,← mul_div_assoc,mul_one]
    exact (denom_bound hr x y hk).2
  have hi' := hi.const_mul (r^4/B^2)
  refine ⟨hi'.mono' ((raw_cont hr hk).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall h),?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hi' (Filter.Eventually.of_forall h)).trans_eq ?_
  rw [integral_const_mul,he]

theorem outer_bound {s : ℝ} (hs : 0 < s) (x : ℝ) :
    1/(s^2+x^2)^2 ≤ 1/s^3 * density s⁻¹ 0 x := by
  unfold density
  rw [add_zero]
  have h : 0 < s^2+x^2 := by positivity
  rw [show (1+(s⁻¹*x)^2) = (s^2+x^2)/s^2 by field_simp]
  rw [inv_div]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination s^2*(s^2+x^2)*sq_nonneg x

end QuadraticTwists.Hilbert.Hecke
