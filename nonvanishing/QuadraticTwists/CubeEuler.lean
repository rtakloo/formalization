import QuadraticTwists.LocalProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # One coordinate of the limiting Hecke law in §11

Sum the even Chebyshev expansion on the whole interval, including its
endpoints. Orthogonality for the base law then determines the moments
of the density in Corollary 1.5.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset Typical Filter Topology MeasureTheory

def densityAt (p : ℕ) (x : ℝ) :=
  (1+1/(p:ℝ)) / ((1+1/(p:ℝ))^2 - x^2/p)

theorem densityAt_denom {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    0 < (1+1/(p:ℝ))^2 - x^2/p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
  rw [sq_abs] at he
  have ht : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  calc
    0 < (1-1/(p:ℝ))^2 := by positivity
    _ = (1+1/(p:ℝ))^2 - 2^2 / (p:ℝ) := by ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right he (by positivity)) _

theorem densityAt_pos {p : ℕ} (hp : p.Prime) (x : Set.Icc (-2:ℝ) 2) :
    0 < densityAt p x.val :=
  div_pos (by positivity) (densityAt_denom hp x.property)

theorem densityAt_continuous {p : ℕ} (hp : p.Prime) :
    Continuous (fun x : Set.Icc (-2:ℝ) 2 => densityAt p x.val) := by
  unfold densityAt
  exact continuous_const.div
    (continuous_const.sub ((continuous_subtype_val.pow 2).div_const (p:ℝ)))
    (fun x => (densityAt_denom hp x.property).ne')

theorem U_continuous (k : ℕ) :
    Continuous (fun x : Set.Icc (-2:ℝ) 2 => U k x.val) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [U] using
      (continuous_const : Continuous (fun _ : Set.Icc (-2:ℝ) 2 => (1:ℝ)))
  | one => simpa only [U] using
      (continuous_subtype_val : Continuous (fun x : Set.Icc (-2:ℝ) 2 => x.val))
  | more k ih ih' =>
    simp only [cheb_rec]
    exact (continuous_subtype_val.mul ih').sub ih

theorem density_term_bound {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx : x ∈ Set.Icc (-2:ℝ) 2) (j : ℕ) :
    |U (2*j) x / (p:ℝ)^j| ≤ Majorant.term j := by
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^j)]
  have he : |U (2*j) x| ≤ 2*(j:ℝ)+1 := by
    simpa using cheb_bound (abs_le.mpr hx) (2*j)
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (p:ℝ)^j)).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _

/-- The recurrence for the entire interval needs no realization of x
as an eigenvalue of a modular form. -/
theorem density_series {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    HasSum (fun j : ℕ => U (2*j) x / (p:ℝ)^j) (densityAt p x) := by
  let f := fun j : ℕ => U (2*j) x / (p:ℝ)^j
  have h : Summable f :=
    Summable.of_norm_bounded _ Majorant.summable fun j =>
      (Real.norm_eq_abs _).trans_le (density_term_bound hp hx j)
  let L := ∑' n, f n
  have hs : HasSum f L := h.hasSum
  have h₁ := (hasSum_nat_add_iff' 1).mpr hs
  have h₂ := (hasSum_nat_add_iff' 2).mpr hs
  have h₃ := (h₁.mul_left ((x^2 - 2)/p)).sub (hs.mul_left ((1/(p:ℝ))^2))
  have hrec : (fun k => f (k+2)) = fun k =>
      ((x^2 - 2)/p) * f (k+1) - (1/(p:ℝ))^2 * f k := by
    funext k
    simp only [f,mul_add,pow_add]
    rw [show 2*2 = (4:ℕ) by decide,show 2*1 = (2:ℕ) by decide,cheb_even]
    simp only [div_eq_mul_inv,mul_inv,← inv_pow]
    ring
  rw [hrec] at h₂
  have h₄ := h₂.unique h₃
  have hf : f 0 = 1 := by simp [f,U]
  have hf' : f 1 = (x^2 - 1) / (p:ℝ) := by simp [f,U,pow_two]
  rw [sum_range_succ,sum_range_one,hf,hf'] at h₄
  have he : L = densityAt p x := by
    rw [densityAt,eq_div_iff (densityAt_denom hp hx).ne']
    linear_combination h₄
  exact he ▸ hs

/-- A single remainder estimate for all primes and all points. -/
theorem density_remainder {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx : x ∈ Set.Icc (-2:ℝ) 2) (n : ℕ) :
    |densityAt p x - ∑ j ∈ range n, U (2*j) x / (p:ℝ)^j| ≤ Majorant.tail n :=
  Majorant.estimate (density_series hp hx) (density_term_bound hp hx) n

theorem density_uniform {p : ℕ} (hp : p.Prime) :
    TendstoUniformlyOn (fun (n : ℕ) x => ∑ j ∈ range n, U (2*j) x / (p:ℝ)^j)
      (densityAt p) atTop (Set.Icc (-2:ℝ) 2) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Majorant.tail_zero.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (density_remainder hp hx n) hn

/-- Termwise integration is valid for any finite measure on the
interval. The summable majorant is independent of the coordinate. -/
theorem density_integral_series (μ : Measure (Set.Icc (-2:ℝ) 2)) [IsFiniteMeasure μ]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    HasSum (fun j : ℕ => (∫ x, U k x.val * U (2*j) x.val ∂μ) / (p:ℝ)^j)
      (∫ x, U k x.val * densityAt p x.val ∂μ) := by
  let F := fun (j : ℕ) (x : Set.Icc (-2:ℝ) 2) => U k x.val * (U (2*j) x.val / (p:ℝ)^j)
  have hs : HasSum (fun j => ∫ x, F j x ∂μ) (∫ x, U k x.val * densityAt p x.val ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun j _ => ((k:ℝ)+1) * Majorant.term j) ?_ ?_ ?_ (integrable_const _) ?_
    · intro j
      exact ((U_continuous k).mul ((U_continuous (2*j)).div_const _)).aestronglyMeasurable
    · intro j
      refine Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs,F,abs_mul]
      exact mul_le_mul (cheb_bound (abs_le.mpr x.property) k)
        (density_term_bound hp x.property j) (abs_nonneg _) (by positivity)
    · exact Eventually.of_forall fun _ => Majorant.summable.mul_left _
    · exact Eventually.of_forall fun x =>
        (density_series hp x.property).mul_left (U k x.val)
  simpa only [F,← mul_div_assoc,integral_div] using hs

/-- The density transforms the base Chebyshev moments to the square
indicator divided by the square root of the prime power. -/
theorem density_integral (μ : Measure (Set.Icc (-2:ℝ) 2)) [IsProbabilityMeasure μ]
    (ortho : ∀ m n : ℕ, (∫ x, U m x.val * U n x.val ∂μ) = if m = n then (1:ℝ) else 0)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∫ x, U k x.val * densityAt p x.val ∂μ) = if Even k then 1 / (Real.sqrt p)^k else 0 := by
  rw [← (density_integral_series μ hp k).tsum_eq]
  simp only [ortho]
  by_cases h : Even k
  · rw [if_pos h]
    obtain ⟨j,rfl⟩ := h.two_dvd
    rw [tsum_eq_single j,if_pos rfl,pow_mul,Real.sq_sqrt (by positivity)]
    intro i hi
    rw [if_neg (by omega : 2*j ≠ 2*i),zero_div]
  · rw [if_neg h]
    have hn (j : ℕ) : k ≠ 2*j := fun e => h (e.symm ▸ even_two_mul j)
    simp [hn]

end QuadraticTwists.Arithmetic.Transfer
