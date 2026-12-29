import HilbertTraceBox
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! §§24–25. The WW dyadic majorant is summable over every integer
coordinate, including negative exponents without a lower cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Boxes
open Finset Real

def side (a : ℤ) := (2:ℝ)^(a:ℝ)
def profile (e : ℝ) (a : ℤ) := (side a)^(3/2-e:ℝ) * min 1 ((side a)^(-3/2:ℝ))

theorem side_pos (a : ℤ) : 0 < side a := by unfold side; positivity

theorem profile_nonneg (e : ℝ) (a : ℤ) : 0 ≤ profile e a := by
  have := side_pos a
  unfold profile
  positivity

theorem profile_sum {e : ℝ} (he : 0 < e) (he' : e < 1/2) : Summable (profile e) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have geom (a : ℝ) (ha : a < 0) : Summable (fun n : ℕ => ((2:ℝ)^a)^n) :=
    summable_geometric_of_lt_one (by positivity)
      (by simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) ha)
  constructor
  · apply Summable.of_nonneg_of_le (fun _ => profile_nonneg _ _) _ (geom (-e) (by linarith))
    intro n
    unfold profile
    have h := side_pos (n:ℤ)
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity :
      0 ≤ side (n:ℤ)^(3/2-e:ℝ))).trans_eq
    rw [← rpow_add h,side,← rpow_mul (by norm_num),← rpow_mul_natCast (by norm_num)]
    push_cast
    congr 1
    ring
  · apply Summable.of_nonneg_of_le (fun _ => profile_nonneg _ _) _
      (geom (e-3/2) (by linarith))
    intro n
    unfold profile
    have h := side_pos (-(n:ℤ))
    apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity :
      0 ≤ side (-(n:ℤ))^(3/2-e:ℝ))).trans_eq
    rw [mul_one,side,← rpow_mul (by norm_num),← rpow_mul_natCast (by norm_num)]
    push_cast
    congr 1
    ring

variable {V : Type*} [Fintype V]

theorem shell_bound {e : ℝ} (he : 0 < e) (he' : e < 1/2) (s : Finset (V → ℤ)) :
    ∑ a ∈ s, ∏ v, profile e (a v) ≤ (∑' n, profile e n)^Fintype.card V := by
  classical
  let t := fun v => s.image (fun a => a v)
  have hs : s ⊆ Fintype.piFinset t :=
    fun a ha => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ ha
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    prod_nonneg fun _ _ => profile_nonneg _ _)).trans ?_
  rw [← prod_univ_sum t (fun _ n => profile e n),← card_univ,← prod_const]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => profile_nonneg _ _)
    (fun v _ => (profile_sum he he').sum_le_tsum (t v) (fun _ _ => profile_nonneg _ _))

theorem shell_summable {e : ℝ} (he : 0 < e) (he' : e < 1/2) :
    Summable (fun a : V → ℤ => ∏ v, profile e (a v)) :=
  summable_of_sum_le (fun _ => prod_nonneg fun _ _ => profile_nonneg _ _) (shell_bound he he')

end QuadraticTwists.Hilbert.Boxes
