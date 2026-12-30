import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.Data.Complex.BigOperators

/-! Lemma 3.3, Step 2. A uniform bound on the complex mass of each
measurable set controls variation over every finite disjoint family. -/

namespace Manin

open MeasureTheory

variable {X ι : Type*} [MeasurableSpace X] {m : ComplexMeasure X} {ε : ℝ}

/-- Bound on finite disjoint measurable families, without requiring
that their union exhaust the space. -/
def PartitionVariationLE (m : ComplexMeasure X) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (s : Fin n → Set X), (∀ i, MeasurableSet (s i)) →
    Pairwise (fun i j => Disjoint (s i) (s j)) → ∑ i, ‖m (s i)‖ ≤ C

/-- Split the real summands into nonnegative and negative groups. -/
theorem sum_abs_le_two_mul_of_subsum {t : Finset ι} {x : ι → ℝ}
    (hb : ∀ u : Finset ι, u ⊆ t → |∑ i ∈ u, x i| ≤ ε) :
    ∑ i ∈ t, |x i| ≤ 2 * ε := by
  let p (i : ι) := 0 ≤ x i
  rw [← Finset.sum_filter_add_sum_filter_not t p, two_mul]
  apply add_le_add
  · have he : (∑ i ∈ t.filter p, |x i|) = ∑ i ∈ t.filter p, x i :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
    rw [he]
    exact (le_abs_self _).trans (hb _ (Finset.filter_subset _ _))
  · have he : (∑ i ∈ t.filter (fun i => ¬ p i), |x i|) =
        ∑ i ∈ t.filter (fun i => ¬ p i), -x i :=
      Finset.sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    rw [he, Finset.sum_neg_distrib]
    exact (neg_le_abs _).trans (hb _ (Finset.filter_subset _ _))

/-- Each coordinate costs at most twice the uniform mass bound. -/
theorem sum_norm_measure_le_four_mul (hb : ∀ S, MeasurableSet S → ‖m S‖ ≤ ε)
    (t : Finset ι) (s : ι → Set X) (hm : ∀ i ∈ t, MeasurableSet (s i))
    (hd : (↑t : Set ι).PairwiseDisjoint s) :
    ∑ i ∈ t, ‖m (s i)‖ ≤ 4 * ε := by
  have hsub (u : Finset ι) (hu : u ⊆ t) : ‖∑ i ∈ u, m (s i)‖ ≤ ε := by
    have hm' (i : ↥u) : MeasurableSet (s i) := hm i (hu i.property)
    have hd' : Pairwise (fun i j : ↥u => Disjoint (s i) (s j)) := by
      intro i j hij
      exact hd (hu i.property) (hu j.property) (fun h => hij (Subtype.ext h))
    rw [← Finset.sum_attach, Finset.attach_eq_univ, ← tsum_fintype,
      ← VectorMeasure.of_disjoint_iUnion hm' hd']
    exact hb _ (MeasurableSet.iUnion hm')
  calc
    _ ≤ ∑ i ∈ t, (|(m (s i)).re| + |(m (s i)).im|) :=
      Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * ε + 2 * ε := by
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · apply sum_abs_le_two_mul_of_subsum
        intro u hu
        rw [← Complex.re_sum]
        exact (Complex.abs_re_le_norm _).trans (hsub u hu)
      · apply sum_abs_le_two_mul_of_subsum
        intro u hu
        rw [← Complex.im_sum]
        exact (Complex.abs_im_le_norm _).trans (hsub u hu)
    _ = 4 * ε := by rw [← add_mul]; norm_num

theorem partitionVariationLE_of_bound (hb : ∀ S, MeasurableSet S → ‖m S‖ ≤ ε) :
    PartitionVariationLE m (4 * ε) := by
  intro n s hm hd
  exact sum_norm_measure_le_four_mul hb Finset.univ s (fun i _ => hm i)
    (fun _ _ _ _ hij => hd hij)

end Manin
