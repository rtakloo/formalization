import Manin.RelativeLaurent
import Manin.TubeCondition
import Manin.PeyreScale
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposition 9.2, Step 1. Separate the finite-field count from the
equal-mass partition of the tube. The bounds allow a rank-zero torus. -/

namespace Manin

open MeasureTheory Set

variable {K I : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p : ℝ} {d : ℕ} {s : Finset I} {n : I → Fin d → ℤ} {a : I → K}

theorem relative_units_card (hq : (Fintype.card K : ℝ) = p) :
    (Fintype.card Kˣ : ℝ) = p - 1 ∧ 1 < p := by
  have hu : (Fintype.card Kˣ : ℝ) = p - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one, hq]
  refine ⟨hu, sub_pos.mp ?_⟩
  rw [← hu]
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem relative_torus_card (hq : (Fintype.card K : ℝ) = p) (d : ℕ) :
    (1 - (d : ℝ) / p) * p ^ d ≤ (Fintype.card (Fin d → Kˣ) : ℝ) := by
  obtain ⟨hu, hp⟩ := relative_units_card hq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsmall : 1 / p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  have h := one_add_mul_le_pow (show -2 ≤ -(1 / p) by linarith) d
  rw [show 1 + (d : ℝ) * -(1 / p) = 1 - (d : ℝ) / p by ring] at h
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hu]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hp0.le d)).trans_eq ?_
  rw [← mul_pow, add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hp0.ne', sub_eq_add_neg]

theorem relative_good_card (hq : (Fintype.card K : ℝ) = p)
    (hn : Set.InjOn n (↑s : Set I)) (ha : ∃ i ∈ s, a i ≠ 0)
    (hd : 3 * (d : ℝ) ≤ p) (hD : 4 * (relativeDegree s n : ℝ) ≤ p - 1) :
    p ^ d / 2 ≤ (Fintype.card {b : Fin d → Kˣ // relativeLaurent s n a b ≠ 0} : ℝ) := by
  have hp := (relative_units_card hq).2
  have hp0 := zero_lt_one.trans hp
  have hratio : (d : ℝ) / p ≤ 1 / 3 := (div_le_iff₀ hp0).mpr (by linarith)
  have hfull := (mul_le_mul_of_nonneg_right
    (show (2 : ℝ) / 3 ≤ 1 - (d : ℝ) / p by linarith) (pow_nonneg hp0.le d)).trans
      (relative_torus_card hq d)
  have hbad := relative_laurent_fraction hn ha
  rw [hq] at hbad
  have hsmall : (relativeDegree s n : ℝ) / (p - 1) ≤ 1 / 4 :=
    (div_le_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  have hpos : 0 < (Fintype.card (Fin d → Kˣ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcount := (div_le_iff₀ hpos).mp (hbad.trans hsmall)
  change p ^ d / 2 ≤ (Fintype.card {b : Fin d → Kˣ // ¬ relativeLaurent s n a b = 0} : ℝ)
  rw [Fintype.card_subtype_compl (fun b => relativeLaurent s n a b = 0),
    Nat.cast_sub (Fintype.card_subtype_le (fun b => relativeLaurent s n a b = 0)),
    Fintype.card_subtype]
  linarith only [hfull, hcount]

variable {Z X : Type*} [Fintype Z] [MeasurableSpace X] {ω : Measure X}
    {T : Set X} {r : ℕ}

theorem relative_mass (hq : (Fintype.card K : ℝ) = p)
    (hn : Set.InjOn n (↑s : Set I)) (ha : ∃ i ∈ s, a i ≠ 0)
    (hd : 3 * (d : ℝ) ≤ p) (hD : 4 * (relativeDegree s n : ℝ) ≤ p - 1)
    (hZ : (3 : ℝ) / 4 * p ^ r ≤ (Fintype.card Z : ℝ))
    {D : Z × {b : Fin d → Kˣ // relativeLaurent s n a b ≠ 0} → Set X}
    (hT : T = ⋃ i, D i) (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hm : ∀ i, MeasurableSet (D i)) (he : ∀ i, ω.real (D i) = 1 / p ^ (r + d + 1))
    [IsFiniteMeasure ω] (hω : ω.real univ ≤ 2) :
    1 / (8 * p) ≤ (peyreProbability ω).real T := by
  have hp : 0 < p := zero_lt_one.trans (relative_units_card hq).2
  have hgood := relative_good_card hq hn ha hd hD
  have hhalf : p ^ r / 2 ≤ (Fintype.card Z : ℝ) := by
    linarith only [hZ, pow_nonneg hp.le r]
  have hprod := mul_le_mul hhalf hgood (by positivity) (Nat.cast_nonneg _)
  have hmass : 1 / (4 * p) ≤ ω.real T := by
    have hcell : 0 < 1 / p ^ (r + d + 1) := by positivity
    rw [measureReal_tube_partition hT hdis hm hcell he, Fintype.card_prod, Nat.cast_mul,
      mul_one_div, div_le_div_iff₀ (show 0 < 4 * p by positivity)
        (show 0 < p ^ (r + d + 1) by positivity), pow_succ, pow_add]
    linarith only [mul_le_mul_of_nonneg_right hprod hp.le]
  have hpos : 0 < ω.real univ :=
    lt_of_lt_of_le (by positivity : 0 < 1 / (4 * p))
      (hmass.trans (measureReal_mono (subset_univ T)))
  have hmeas : MeasurableSet T := hT.symm ▸ MeasurableSet.iUnion hm
  rw [peyreProbability, cond_real_tube_subset hmeas (subset_univ _), le_div_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 1 / (8 * p))).trans
    (le_trans ?_ hmass)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (show 0 < 8 * p by positivity)
    (show 0 < 4 * p by positivity)]
  linarith

end Manin
