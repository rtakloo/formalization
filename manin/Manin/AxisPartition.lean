import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Manin.ProductApprox
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Normed.Group.Constructions

/-! Lemma 3.3. One scalar partition on a compact interval serves
every coordinate of a rectangular approximation. -/

namespace Manin
open Set Metric

theorem exists_axis_partition {R δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (q : Fin n → ℝ → ℝ),
      (∀ i, ‖a i‖ ≤ R) ∧ (∀ i, Continuous (q i)) ∧ (∀ i x, 0 ≤ q i x) ∧
      (∀ x, ‖x‖ ≤ R → ∑ i, q i x = 1) ∧ (∀ x, ∑ i, q i x ≤ 1) ∧
      ∀ i x, q i x ≠ 0 → dist x (a i) < δ ∧ ‖x‖ < R+1 := by
  classical
  let K := closedBall (0 : ℝ) R
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun z : K => ball z.val δ)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hδ⟩)
  let e := Fintype.equivFin ↥t
  let a : Fin (Fintype.card ↥t) → ℝ := fun i => (e.symm i).val.val
  have cover : K ⊆ ⋃ i, ball (a i) δ ∩ ball 0 (R+1) := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨e ⟨z,hz⟩,by simpa [a] using hx',
      mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (lt_add_one _))⟩
  obtain ⟨q,hq⟩ := PartitionOfUnity.exists_isSubordinate hk.isClosed
    (fun i => ball (a i) δ ∩ ball 0 (R+1)) (fun _ => isOpen_ball.inter isOpen_ball) cover
  refine ⟨_,a,fun i x => q i x,fun i => ?_,fun i => (q i).continuous,q.nonneg,?_,?_,?_⟩
  · exact mem_closedBall_zero_iff.mp (e.symm i).val.property
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using q.sum_eq_one (mem_closedBall_zero_iff.mpr hx)
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using q.sum_le_one x
  · intro i x hx
    exact ⟨mem_ball.mp (hq i (subset_closure hx)).1,
      mem_ball_zero_iff.mp (hq i (subset_closure hx)).2⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem exists_tensor_approximation {F : (I → ℝ) → ℂ} (hc : Continuous F)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → F x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : (I → Fin n) → ℂ) (q : Fin n → ℝ → ℂ),
      (∀ i, Continuous (q i)) ∧ (∀ i x, R+1 ≤ ‖x‖ → q i x = 0) ∧
      ∀ x : I → ℝ, ‖F x - ∑ u : I → Fin n, a u * ∏ j, q (u j) (x j)‖ ≤ ε := by
  have hp : 0 ≤ R+1 := by positivity
  have hk : IsCompact (closedBall (0 : I → ℝ) (R+1)) := isCompact_closedBall _ _
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  obtain ⟨n,b,q,hb,hq,hn,ho,hl,hu⟩ := exists_axis_partition (R := R) hδ
  let y (u : I → Fin n) : I → ℝ := fun j => b (u j)
  refine ⟨n,fun u => F (y u),fun i x => (q i x : ℂ),
    fun i => Complex.continuous_ofReal.comp (hq i),?_,?_⟩
  · intro i x hx
    have hz : q i x = 0 := Classical.byContradiction fun h => (not_le.mpr (hu i x h).2) hx
    exact (congrArg Complex.ofReal hz).trans Complex.ofReal_zero
  intro x
  let p (u : I → Fin n) := ∏ j, q (u j) (x j)
  have hpn (u) : 0 ≤ p u := Finset.prod_nonneg fun j _ => hn _ _
  have hsum : ∑ u, p u = ∏ j, ∑ i, q i (x j) :=
    (Fintype.prod_sum (κ := fun _ : I => Fin n) (fun j i => q i (x j))).symm
  have hle : ∑ u, p u ≤ 1 := by
    rw [hsum]
    exact Finset.prod_le_one (fun j _ => Finset.sum_nonneg fun i _ => hn i _) (fun j _ => hl _)
  have hmass : F x * ∑ u, (p u : ℂ) = F x := by
    by_cases hx : ‖x‖ ≤ R
    · have h1 : ∏ j, ∑ i, q i (x j) = 1 :=
        Finset.prod_eq_one fun j _ => ho _ ((norm_le_pi_norm x j).trans hx)
      rw [← Complex.ofReal_sum,hsum,h1,Complex.ofReal_one,mul_one]
    · rw [hs x (not_le.mp hx),zero_mul]
  simp_rw [← Complex.ofReal_prod]
  change ‖F x - ∑ u, F (y u) * (p u : ℂ)‖ ≤ ε
  calc
    _ = ‖∑ u, (F x - F (y u)) * (p u : ℂ)‖ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,hmass]
    _ ≤ ∑ u, ‖(F x - F (y u)) * (p u : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ u, ε * p u := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h : p u = 0
      · simp [h]
      have hi (j : I) : q (u j) (x j) ≠ 0 := fun he =>
        h (Finset.prod_eq_zero (Finset.mem_univ j) he)
      have hx : ‖x‖ ≤ R+1 := (pi_norm_le_iff_of_nonneg hp).mpr fun j => (hu _ _ (hi j)).2.le
      have hy : ‖y u‖ ≤ R+1 := (pi_norm_le_iff_of_nonneg hp).mpr fun j =>
        (hb (u j)).trans (lt_add_one _).le
      have hd' : dist x (y u) < δ := (dist_pi_lt_iff hδ).mpr fun j => (hu _ _ (hi j)).1
      have ht := hd x (mem_closedBall_zero_iff.mpr hx) (y u) (mem_closedBall_zero_iff.mpr hy) hd'
      rw [dist_eq_norm] at ht
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpn u)]
      exact mul_le_mul_of_nonneg_right ht.le (hpn u)
    _ ≤ ε := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hε.le hle

end Manin
