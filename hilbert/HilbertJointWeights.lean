import HilbertWeightPartition

/-! §23. The two conductor/sign tests act on the same line. Their
joint multipliers form a product partition. The mass at the actual
pair gives an error estimate independent of the selected set's size. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Filter
open scoped Classical Topology

def jointLabels (R : ℕ) : Finset JointLabel := localLabels R ×ˢ localLabels R
def jointWeight (m : ℕ) (x y : ℝ) (p u : JointLabel) :=
  localWeight m x p.1 u.1 * localWeight m y p.2 u.2

theorem joint_nonneg (m : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (p u : JointLabel) :
    0 ≤ jointWeight m x y p u :=
  mul_nonneg (local_weight_nonneg m hx _ _) (local_weight_nonneg m hy _ _)

theorem joint_partition (m : ℕ) (x y : ℝ) (p : JointLabel) (R : ℕ) (hr : 1 ≤ R) :
    ∑ u ∈ jointLabels R, jointWeight m x y p u =
      if p ∈ jointLabels R then 1 else 0 := by
  rw [jointLabels,sum_product]
  simp only [jointWeight,← mul_sum,← sum_mul,local_partition m _ _ R hr,
    levelValue,mem_product,mem_labels]
  by_cases h : p.1.1 ≤ R <;> by_cases k : p.2.1 ≤ R <;> simp [h,k]

theorem joint_selection (m : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (p : JointLabel) (T : Finset JointLabel) : ∑ u ∈ T, jointWeight m x y p u ≤ 1 := by
  let R := max 1 (T.sup fun u => max u.1.1 u.2.1)
  have hr : 1 ≤ R := le_max_left _ _
  have ht : T ⊆ jointLabels R := by
    intro u hu
    have hb : max u.1.1 u.2.1 ≤ R :=
      (le_sup (f:=fun u : JointLabel => max u.1.1 u.2.1) hu).trans (le_max_right _ _)
    rw [jointLabels,mem_product,mem_labels,mem_labels]
    exact max_le_iff.mp hb
  refine (sum_le_sum_of_subset_of_nonneg ht (fun u _ _ => joint_nonneg m hx hy p u)).trans ?_
  rw [joint_partition m x y p R hr]
  split <;> norm_num

theorem joint_cutoff (m : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (p : JointLabel) (R : ℕ) (hr : 1 ≤ R) (T : Finset JointLabel)
    (ht : T ⊆ jointLabels R) (hp : p ∉ jointLabels R) :
    ∑ u ∈ T, jointWeight m x y p u = 0 := by
  have h := sum_le_sum_of_subset_of_nonneg ht (fun u _ _ => joint_nonneg m hx hy p u)
  rw [joint_partition m x y p R hr,if_neg hp] at h
  exact le_antisymm h (sum_nonneg fun u _ => joint_nonneg m hx hy p u)

theorem joint_weights (m : ℕ) {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1)
    (p : JointLabel) (hp : admissibleLabel p.1) (hq : admissibleLabel p.2)
    (T : Finset JointLabel) :
    0 ≤ ∑ u ∈ T, jointWeight m x y p u ∧ (∑ u ∈ T, jointWeight m x y p u) ≤ 1 ∧
      |(∑ u ∈ T, jointWeight m x y p u) - (if p ∈ T then 1 else 0)| ≤ 2*r^(2*m) := by
  have hn := (abs_nonneg x).trans hx
  have h1 := joint_nonneg m (hx.trans hr) (hy.trans hr) p
  have h2 := joint_selection m (hx.trans hr) (hy.trans hr) p
  have hb : 1 - 2*r^(2*m) ≤ jointWeight m x y p p := by
    have he : 0 ≤ 1 - r^(2*m) := sub_nonneg.mpr (pow_le_one₀ hn hr)
    refine le_trans ?_ (mul_le_mul (local_diagonal m hx p.1 hp) (local_diagonal m hy p.2 hq)
      he (local_weight_nonneg m (hx.trans hr) _ _))
    nlinarith [sq_nonneg (r^(2*m))]
  have h0 := sum_nonneg (s:=T) fun u _ => h1 u
  refine ⟨h0,h2 T,?_⟩
  by_cases ht : p ∈ T
  · have hlow := hb.trans (single_le_sum (f:=jointWeight m x y p) (fun u _ => h1 u) ht)
    rw [if_pos ht,abs_of_nonpos (sub_nonpos.mpr (h2 T))]
    linarith
  have hh := h2 (insert p T)
  rw [sum_insert ht] at hh
  rw [if_neg ht,sub_zero,abs_of_nonneg h0]
  linarith

theorem uniform_joint_weights {r δ : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∀ (T : Finset JointLabel) (p : JointLabel),
      admissibleLabel p.1 → admissibleLabel p.2 → ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      |(∑ u ∈ T, jointWeight m x y p u) - (if p ∈ T then 1 else 0)| < δ := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith : r^2 < 1)
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds (half_pos hd))] with m hm he
  refine ⟨hm,fun T p hp hq x y hx hy => ?_⟩
  refine lt_of_le_of_lt (joint_weights m hx hy h1.le p hp hq T).2.2 ?_
  rw [pow_mul]
  linarith

end QuadraticTwists.Hilbert.Hecke
