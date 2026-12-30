import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lemma 3.2. The omitted locus is covered by full fibers above the bad
codimension-two stratum and smaller exceptional parts over the boundary.
Only upper bounds on the cardinalities and individual masses are used. -/

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal

namespace Manin

/-- The two covers can overlap. Only the individual pieces need finite mass. -/
theorem measureReal_badLifts_le {Y I J : Type*} [MeasurableSpace Y] {μ : Measure Y} {R : Set Y}
    {s : Finset I} {t : Finset J} {F : I → Set Y} {G : J → Set Y}
    {A B D q : ℝ} {n : ℕ} (hq : 0 < q) (hA : 0 ≤ A)
    (hcov : R ⊆ (⋃ a ∈ s, F a) ∪ ⋃ b ∈ t, G b)
    (hs : (s.card : ℝ) ≤ D * (q ^ n / q ^ 2))
    (ht : (t.card : ℝ) ≤ B * (q ^ n / q))
    (hF : ∀ a ∈ s, μ.real (F a) ≤ A / q ^ n)
    (hG : ∀ b ∈ t, μ.real (G b) ≤ A / q ^ (n + 1))
    (hf : ∀ a ∈ s, μ (F a) ≠ ⊤) (hg : ∀ b ∈ t, μ (G b) ≠ ⊤) :
    μ.real R ≤ A * (D + B) * (q⁻¹ ^ 2) := by
  have hfs : μ (⋃ a ∈ s, F a) < ⊤ :=
    measure_biUnion_lt_top (f := F) s.finite_toSet (fun a ha => (hf a ha).lt_top)
  have hgt : μ (⋃ b ∈ t, G b) < ⊤ :=
    measure_biUnion_lt_top (f := G) t.finite_toSet (fun b hb => (hg b hb).lt_top)
  have hf' : μ.real (⋃ a ∈ s, F a) ≤ D * (q ^ n / q ^ 2) * (A / q ^ n) := by
    refine (measureReal_biUnion_finset_le s F).trans ((Finset.sum_le_sum hF).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (div_nonneg hA (pow_pos hq _).le)
  have hg' : μ.real (⋃ b ∈ t, G b) ≤ B * (q ^ n / q) * (A / q ^ (n + 1)) := by
    refine (measureReal_biUnion_finset_le t G).trans ((Finset.sum_le_sum hG).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (div_nonneg hA (pow_pos hq _).le)
  refine (measureReal_mono hcov (measure_union_ne_top hfs.ne hgt.ne)).trans ?_
  refine (measureReal_union_le _ _).trans ((add_le_add hf' hg').trans_eq ?_)
  rw [pow_succ q n]
  field_simp
  ring

/-- The same constant works for varying residue fields, index sets and measures. -/
theorem isBigO_badLifts {Y I J : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    {μ : ∀ i, Measure (Y i)} {R : ∀ i, Set (Y i)}
    {s : ∀ i, Finset (I i)} {t : ∀ i, Finset (J i)}
    {F : ∀ i, I i → Set (Y i)} {G : ∀ i, J i → Set (Y i)}
    {A B D : ℝ} {q : ℕ → ℝ} {n : ℕ} (hq : ∀ i, 0 < q i) (hA : 0 ≤ A)
    (hcov : ∀ i, R i ⊆ (⋃ a ∈ s i, F i a) ∪ ⋃ b ∈ t i, G i b)
    (hs : ∀ i, ((s i).card : ℝ) ≤ D * (q i ^ n / q i ^ 2))
    (ht : ∀ i, ((t i).card : ℝ) ≤ B * (q i ^ n / q i))
    (hF : ∀ i, ∀ a ∈ s i, (μ i).real (F i a) ≤ A / q i ^ n)
    (hG : ∀ i, ∀ b ∈ t i, (μ i).real (G i b) ≤ A / q i ^ (n + 1))
    (hf : ∀ i, ∀ a ∈ s i, μ i (F i a) ≠ ⊤) (hg : ∀ i, ∀ b ∈ t i, μ i (G i b) ≠ ⊤) :
    (fun i => (μ i).real (R i)) =O[atTop] (fun i => (q i)⁻¹ ^ 2) := by
  refine IsBigO.of_bound (A * (D + B)) (Eventually.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (sq_nonneg _)]
  exact measureReal_badLifts_le (hq i) hA (hcov i) (hs i) (ht i) (hF i) (hG i) (hf i) (hg i)

end Manin
