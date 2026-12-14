import QuadraticTwists.CubeBox
import QuadraticTwists.SatoTate
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Consequences of one-dimensional Chebyshev orthogonality -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset Typical MeasureTheory

/-- The kernel reproducing the first n Chebyshev polynomials. -/
def chebKernel (n : ℕ) (x y : Segment) :=
  ∑ k ∈ range n, U k x.val * U k y.val

theorem chebKernel_continuous (n : ℕ) (x : Segment) : Continuous (chebKernel n x) :=
  continuous_finset_sum _ fun k _ => continuous_const.mul (U_continuous k)

variable (μ : Measure Segment) [IsProbabilityMeasure μ]
    (ortho : ∀ m n : ℕ, (∫ x, U m x.val * U n x.val ∂μ) = if m = n then (1:ℝ) else 0)

include ortho in
theorem chebKernel_reproduces (n : ℕ) (x : Segment) {m : ℕ} (hm : m < n) :
    (∫ y, U m y.val * chebKernel n x y ∂μ) = U m x.val := by
  simp only [chebKernel, Finset.mul_sum, mul_left_comm (U m _)]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, ortho]
    simp [hm]
  · intro k _
    exact (continuous_const.mul ((U_continuous m).mul (U_continuous k))).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact

include ortho in
theorem chebKernel_norm (n : ℕ) (x : Segment) :
    (∫ y, chebKernel n x y ^ 2 ∂μ) = chebKernel n x x := by
  have h (y : Segment) : chebKernel n x y ^ 2 =
      ∑ k ∈ range n, U k x.val * (U k y.val * chebKernel n x y) := by
    rw [sq, chebKernel, Finset.sum_mul]
    simp only [chebKernel, mul_assoc]
  simp_rw [h]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, chebKernel_reproduces μ ortho n x (mem_range.mp hk)]
  · intro k _
    exact (continuous_const.mul ((U_continuous k).mul (chebKernel_continuous n x))).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact

theorem chebKernel_growth (n : ℕ) (x : Segment) :
    (n:ℝ) ≤ 2 * chebKernel (2*n) x x := by
  induction n with
  | zero => simp [chebKernel]
  | succ n ih =>
    have hm : -(x.val * U (2*n+1) x.val * U (2*n) x.val) ≤
        2 * |U (2*n+1) x.val| * |U (2*n) x.val| := by
      apply (neg_le_abs _).trans
      rw [abs_mul,abs_mul]
      have hx : |x.val| ≤ 2 := abs_le.mpr x.property
      gcongr
    have hs := sq_nonneg (|U (2*n+1) x.val| - |U (2*n) x.val|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    unfold chebKernel at *
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, Nat.cast_succ]
    linarith only [hm, hs, ih, cheb_invariant x.val (2*n)]

include ortho in
theorem cheb_noAtoms : NoAtoms μ := by
  constructor
  intro x
  by_contra ha
  have hp : 0 < μ.real {x} := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top μ {x})).mp ha))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / μ.real {x})
  have ht := (div_lt_iff₀ hp).mp hn
  have hgt : 1 < μ.real {x} * chebKernel (2*n) x x := by
    linarith only [ht, mul_le_mul_of_nonneg_left (chebKernel_growth n x) hp.le]
  have hk : 0 < chebKernel (2*n) x x := pos_of_mul_pos_right (by linarith : 0 <
      μ.real {x} * chebKernel (2*n) x x) hp.le
  have hi : Integrable (fun y => chebKernel (2*n) x y ^ 2) μ :=
    ((chebKernel_continuous _ x).pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hb := setIntegral_le_integral (s := {x}) hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  rw [integral_singleton, smul_eq_mul, chebKernel_norm μ ortho, sq, ← mul_assoc] at hb
  exact (not_lt_of_ge hb) (by simpa using mul_lt_mul_of_pos_right hgt hk)

/-- Christoffel–Darboux without division, including the diagonal. -/
theorem chebKernel_CD (n : ℕ) (x y : Segment) :
    (x.val - y.val) * chebKernel (n+1) x y =
      U (n+1) x.val * U n y.val - U n x.val * U (n+1) y.val := by
  induction n with
  | zero => simp [chebKernel, U]
  | succ n ih =>
    have he : chebKernel (n+2) x y =
        chebKernel (n+1) x y + U (n+1) x.val * U (n+1) y.val := sum_range_succ _ _
    rw [he, mul_add, ih, cheb_rec x.val n, cheb_rec y.val n]
    ring

theorem cheb_weight_bound (x : Segment) (n : ℕ) :
    (4 - x.val^2) * U n x.val ^ 2 ≤ 4 := by
  nlinarith only [cheb_invariant x.val n, sq_nonneg (2 * U (n+1) x.val - x.val * U n x.val)]

include ortho in
theorem chebKernel_distance (n : ℕ) (x : Segment) {δ : ℝ}
    (hd : ∀ᵐ y ∂μ, δ ≤ (x.val - y.val)^2) :
    δ * chebKernel (n+1) x x ≤
      2 * (U (n+1) x.val ^ 2 + U n x.val ^ 2) := by
  have hi (m : ℕ) : Integrable (fun y : Segment => U m y.val ^ 2) μ :=
    ((U_continuous m).pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have ho (m : ℕ) : (∫ y, U m y.val ^ 2 ∂μ) = 1 := by simp only [sq, ortho, if_true]
  have hk : Integrable (fun y => chebKernel (n+1) x y ^ 2) μ :=
    ((chebKernel_continuous _ x).pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hi₁ := (hi n).const_mul (U (n+1) x.val ^ 2)
  have hi₂ := (hi (n+1)).const_mul (U n x.val ^ 2)
  have hm := integral_mono_ae (hk.const_mul δ) ((hi₁.add hi₂).const_mul 2)
  simp only [Pi.add_apply, integral_const_mul, chebKernel_norm μ ortho, integral_add hi₁ hi₂, ho, mul_one] at hm
  apply hm
  filter_upwards [hd] with y hy
  apply (mul_le_mul_of_nonneg_right hy (sq_nonneg (chebKernel (n+1) x y))).trans
  rw [← mul_pow, chebKernel_CD]
  nlinarith only [sq_nonneg (U (n+1) x.val * U n y.val + U n x.val * U (n+1) y.val)]

include ortho in
/-- Every nonempty relatively open set contains an interior point of
the segment. At such a point the two end terms in Christoffel–Darboux
are bounded independently of the degree, while the kernel grows. -/
theorem cheb_openPos : Measure.IsOpenPosMeasure μ := by
  constructor
  intro W hW hne hzero
  haveI : Nontrivial Segment :=
    ⟨⟨⟨0, by constructor <;> norm_num⟩, ⟨1, by constructor <;> norm_num⟩,
      fun he => zero_ne_one (congrArg Subtype.val he : (0:ℝ) = 1)⟩⟩
  obtain ⟨a,b,hab,hw⟩ := hW.exists_Ioo_subset hne
  obtain ⟨x,hax,hxb⟩ := exists_between hab
  have hp : 0 < 4 - x.val^2 := by
    have hlo : -2 < x.val := a.property.1.trans_lt hax
    have hhi : x.val < 2 := lt_of_lt_of_le hxb b.property.2
    nlinarith only [mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)]
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW x (hw ⟨hax,hxb⟩)
  have hd : ∀ᵐ y ∂μ, r^2 ≤ (x.val - y.val)^2 := by
    have ho : ∀ᵐ y ∂μ, y ∉ W := by simpa [ae_iff] using hzero
    filter_upwards [ho] with y hy
    have he : r ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_gt fun hl => hy (hsub (Metric.mem_ball.mpr hl))
    rw [Subtype.dist_eq, Real.dist_eq] at he
    simpa only [sq_abs] using pow_le_pow_left₀ hr.le he 2
  obtain ⟨n, hn⟩ := exists_nat_gt (32 / ((4 - x.val^2) * r^2))
  have ht := (div_lt_iff₀ (by positivity : 0 < (4 - x.val^2) * r^2)).mp hn
  have hg : (n:ℝ) ≤ 2 * chebKernel (2*n+1) x x := by
    apply (chebKernel_growth n x).trans
    unfold chebKernel
    rw [sum_range_succ]
    nlinarith only [sq_nonneg (U (2*n) x.val)]
  have hb := chebKernel_distance μ ortho (2*n) x hd
  linarith only [ht, mul_le_mul_of_nonneg_left hg (mul_pos hp (sq_pos_of_pos hr)).le,
    mul_le_mul_of_nonneg_left hb hp.le, cheb_weight_bound x (2*n), cheb_weight_bound x (2*n+1)]

theorem satoTate_noAtoms : NoAtoms satoTate := by
  letI := satoTate_probability
  exact cheb_noAtoms _ satoTate_ortho

theorem satoTate_openPos : Measure.IsOpenPosMeasure satoTate := by
  letI := satoTate_probability
  exact cheb_openPos _ satoTate_ortho

end QuadraticTwists.Arithmetic.Transfer
