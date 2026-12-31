import Manin.PadicRaw
import Manin.TubeCondition

/-! Lemmas 6.2 and 6.3. Normalize once on the entire first-contact tube.
Exceptional cells contribute to its mass with exactly the same weight. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set

variable {p m d : ℕ} [hp : Fact p.Prime] {D P : Type*} [MeasurableSpace D]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    {μ : Measure D} {V : Set D} {f : D → ℚ_[p]} {T : P → Set D}
    {σ : Measure ℤ_[p]} [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ]

theorem padic_partition [Fintype P] (E : Finset P) (hV : V = ⋃ i, T i)
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (h : ∀ i, PadicRaw σ μ f m d (T i) (i ∉ E)) :
    (∀ i, MeasurableSet (T i)) ∧
    (∀ i, μ.real (T i) = ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1)) ∧
    μ.real V = (Fintype.card P : ℝ) * ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1) ∧
    (∀ i ∉ E, PadicPoint (cond μ V) f m (T i)) := by
  have hc (i : P) := padic_raw_cell (h i) (V := V) (by rw [hV]; exact subset_iUnion T i)
  have hm := fun i => (hc i).1
  have he := fun i => (hc i).2.1
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpos := div_pos (sub_pos.mpr hp') (pow_pos (zero_lt_one.trans hp') (d + 1))
  refine ⟨hm,he,?_,fun i => (hc i).2.2⟩
  rw [measureReal_tube_partition hV hd hm hpos he, mul_div_assoc]

end Manin
