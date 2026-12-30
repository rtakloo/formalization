import Manin.TubeCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Lemma 6.3. The exceptional denominator is the number of points on
the chosen component. The ambient measure may be infinite. -/

namespace Manin
open MeasureTheory ProbabilityTheory Set

variable {X P : Type*} [MeasurableSpace X] [Fintype P]
    {T : Set X} {μ : Measure X} {D : P → Set X} {M p C N : ℝ}

theorem shell_exceptional_fraction (hp : 0 < p) (hN : 0 < N) (hC : 0 ≤ C)
    (E : Finset P) (he : (E.card : ℝ) ≤ C * N / p)
    (hn : N/2 ≤ (Fintype.card P : ℝ)) :
    (E.card : ℝ) / Fintype.card P ≤ (2*C)/p := by
  have hc : 0 < (Fintype.card P : ℝ) := lt_of_lt_of_le (half_pos hN) hn
  rw [div_le_div_iff₀ hc hp]
  apply ((le_div_iff₀ hp).mp he).trans
  nlinarith [mul_le_mul_of_nonneg_left hn hC]

theorem shell_point_lower (hp : 0 < p) (hN : 0 < N) (B : ℝ)
    (hb : (2*B)^2 ≤ p)
    (he : |(Fintype.card P : ℝ) - N| ≤ B * N * Real.sqrt p⁻¹) :
    N/2 ≤ (Fintype.card P : ℝ) := by
  have hs : B * Real.sqrt p⁻¹ ≤ 1/2 := by
    rw [Real.sqrt_inv,mul_inv_le_iff₀ (Real.sqrt_pos.mpr hp)]
    linarith [Real.le_sqrt_of_sq_le hb]
  have ha := (abs_le.mp he).1
  linarith [mul_le_mul_of_nonneg_left hs hN.le]

theorem shell_bad_probability [DecidableEq P] [Nonempty P]
    (hT : T = ⋃ a, D a) (hd : Pairwise (fun a b => Disjoint (D a) (D b)))
    (hm : ∀ a, MeasurableSet (D a)) (hM : 0 < M) (he : ∀ a, μ.real (D a) = M)
    (hp : 0 < p) (hN : 0 < N) (hC : 0 ≤ C)
    (E : Finset P) (hb : (E.card : ℝ) ≤ C * N / p)
    (hn : N/2 ≤ (Fintype.card P : ℝ)) :
    (ProbabilityTheory.cond μ T).real (⋃ a ∈ Eᶜ, D a)ᶜ ≤ (2*C)/p := by
  letI := isProbabilityMeasure_cond_tube hT hd hm hM he
  have hc : (Fintype.card P : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [measureReal_compl (Finset.measurableSet_biUnion _ (fun a _ => hm a)),
    measureReal_univ_eq_one, cond_real_tube_points hT hd hm hM he,
    Finset.card_compl, Nat.cast_sub (Finset.card_le_univ E), sub_div, div_self hc, sub_sub_cancel]
  exact shell_exceptional_fraction hp hN hC E hb hn

end Manin
