import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! Provisional A142. arXiv:2612.37749v1, §28, Corollary 28.3, lines 6697–6740.
For one record, a difference in the kernel of the evaluation list gives the
coefficient vector. The count of distinct rational primes dividing a nonzero
integer bounds the number of hits. The evaluations, clearing, norm estimates
and comparison with the geometric section are inputs. -/

namespace Manin

open Filter Real
open scoped Classical

/-- The box has one integer coordinate in `[0,m]` per monomial. Its logarithmic
size exceeds that of the additive group of evaluation lists. -/
theorem unitary_coefficient_collision {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
    (E : (ι → ℤ) →+ G) {m : ℕ} {A D : ℝ}
    (hbox : A ≤ log ((m + 1 : ℕ) : ℝ) * Fintype.card ι)
    (hlist : log (Fintype.card G : ℝ) ≤ D) (hgap : D < A) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ (m : ℤ)) ∧ E z = 0 := by
  let coeff (x : ι → Fin (m + 1)) (i : ι) : ℤ := (x i).val
  have hc : Fintype.card G < Fintype.card (ι → Fin (m + 1)) := by
    have hp : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hb : 0 < (Fintype.card (ι → Fin (m + 1)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (log_lt_log_iff hp hb).mp
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, mul_comm]
    exact hlist.trans_lt (hgap.trans_le hbox)
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (E ∘ coeff) hc
  refine ⟨coeff x - coeff y, ?_, ?_, (map_sub E _ _).trans (sub_eq_zero.mpr he)⟩
  · intro hz
    apply hxy
    funext i
    apply Fin.ext
    exact Int.natCast_inj.mp (congrFun (sub_eq_zero.mp hz) i)
  · intro i
    change |((x i).val : ℤ) - (y i).val| ≤ (m : ℤ)
    have hx := (x i).isLt
    have hy := (y i).isLt
    rw [abs_le]
    omega

/-- The evaluation lists lose three more powers of `L` than the coefficient box.
The comparison is uniform in the degree parameter `Q` and dimension `n`. -/
theorem unitary_coefficient_gap {a d : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q : ℝ}, 0 < Q → ∀ n : ℕ,
      d * Q ^ (n + 1) / L ^ (2 * n + 4) < a * Q ^ (n + 1) / L ^ (2 * n + 1) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_pow_atTop (n := 3) (by decide)).eventually (eventually_gt_atTop (d / a))]
    with L hL hlarge
  intro Q hQ n
  have hd : d / L ^ 3 < a := by
    rw [div_lt_iff₀ (pow_pos hL 3), mul_comm]
    exact (div_lt_iff₀ ha).mp hlarge
  rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega, pow_add L]
  calc
    _ = d / L ^ 3 * (Q ^ (n + 1) / L ^ (2 * n + 1)) := by ring
    _ < a * (Q ^ (n + 1) / L ^ (2 * n + 1)) := mul_lt_mul_of_pos_right hd (by positivity)
    _ = _ := by rw [mul_div_assoc]

/-- A hit contributes a distinct prime factor of the absolute value of the
cleared integer, which may itself be the norm of an algebraic integer. -/
theorem unitary_norm_hit_card {Q : ℝ} {T H : Finset ℕ} {N : ℤ} (hQ : 1 < Q)
    (hT : ∀ p ∈ T, p.Prime ∧ Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q)
    (hH : H ⊆ T) (hN : N ≠ 0) (hdvd : ∀ p ∈ H, (p : ℤ) ∣ N) :
    (H.card : ℝ) ≤ log |(N : ℝ)| / log Q := by
  have hn : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  have hs : H ⊆ N.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hT p (hH hp)).1,
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hdvd p hp)), hn.ne'⟩
  have hd : (∏ p ∈ H, p) ∣ N.natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have hprod : Q ^ H.card ≤ (N.natAbs : ℝ) := by
    calc
      Q ^ H.card = ∏ _p ∈ H, Q := by simp
      _ ≤ ∏ p ∈ H, (p : ℝ) := Finset.prod_le_prod
        (fun _ _ ↦ (zero_lt_one.trans hQ).le) fun p hp ↦ (hT p (hH hp)).2.1
      _ ≤ (N.natAbs : ℝ) := by
        rw [← Nat.cast_prod, Nat.cast_le]
        exact Nat.le_of_dvd hn hd
  have hl := log_le_log (pow_pos (zero_lt_one.trans hQ) _) hprod
  rw [log_pow, Int.cast_natAbs, Int.cast_abs] at hl
  exact (le_div_iff₀ (log_pos hQ)).mpr hl

/-- The lower count for the selected set is weakened by `L^(-1/4)`.
The threshold in `L = log B` depends only on the two comparison constants. -/
theorem unitary_norm_hit_zero {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q : ℝ} {T H : Finset ℕ} {N : ℤ}, 1 < Q →
      (∀ p ∈ T, p.Prime ∧ Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) → H ⊆ T →
      c * L ^ (-(1 : ℝ) / 4) * (Q / log Q) ≤ (T.card : ℝ) →
      (∀ p ∈ H, (p : ℤ) ∣ N) → (N ≠ 0 → log |(N : ℝ)| ≤ C * (Q / L)) →
      L ^ (-(1 : ℝ) / 2) ≤ (H.card : ℝ) / T.card → N = 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (eventually_gt_atTop (C / c))] with L hL hlarge
  intro Q T H N hQ hT hH hcount hdvd hnorm hfrac
  by_contra hn
  have hq := zero_lt_one.trans hQ
  have hlog := log_pos hQ
  have ht : 0 < (T.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos hc (rpow_pos_of_pos hL _)) (div_pos hq hlog)) hcount
  have hh := (le_div_iff₀ ht).mp hfrac
  have hu := (le_div_iff₀ hlog).mp (unitary_norm_hit_card hQ hT hH hn hdvd)
  have hl : C < c * L ^ (1 / 4 : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hlarge
  apply not_lt_of_ge (hu.trans (hnorm hn))
  calc
    C * (Q / L) < c * L ^ (1 / 4 : ℝ) * (Q / L) :=
      mul_lt_mul_of_pos_right hl (div_pos hq hL)
    _ = L ^ (-(1 : ℝ) / 2) * (c * L ^ (-(1 : ℝ) / 4) * (Q / log Q)) * log Q := by
      rw [← mul_assoc (L ^ _) (c * _), mul_assoc (_ * _) (Q / log Q), div_mul_cancel₀ _ hlog.ne']
      rw [mul_left_comm (L ^ _) c, ← rpow_add hL,
        show -(1 : ℝ) / 2 + -(1 : ℝ) / 4 = 1 / 4 + -1 by norm_num, rpow_add hL]
      rw [div_eq_mul_inv, rpow_neg_one]
      ring
    _ ≤ (H.card : ℝ) * log Q := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hcount (rpow_nonneg hL.le _)).trans hh) hlog.le

/-- The difference is chosen before the frame. Outside its zero locus the hit
fraction is strictly smaller than the threshold, provided the cleared value
and its integer norm satisfy the stated comparisons. -/
theorem unitary_norm_hit_section {a d c C : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q : ℝ} {T : Finset ℕ}, 1 < Q →
      (∀ p ∈ T, p.Prime ∧ Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) →
      c * L ^ (-(1 : ℝ) / 4) * (Q / log Q) ≤ (T.card : ℝ) →
      ∀ {ι G X R : Type} [Fintype ι] [AddCommGroup G] [Fintype G] [Zero R]
        (E : (ι → ℤ) →+ G) (value : (ι → ℤ) → X → R) (norm : R → ℤ)
        (sectionOf : (ι → ℤ) → X → Prop) (hits : X → Finset ℕ) {m n : ℕ},
        a * Q ^ (n + 1) / L ^ (2 * n + 1) ≤ log ((m + 1 : ℕ) : ℝ) * Fintype.card ι →
        log (Fintype.card G : ℝ) ≤ d * Q ^ (n + 1) / L ^ (2 * n + 4) →
        (∀ y, norm y = 0 → y = 0) → (∀ z x, value z x = 0 → sectionOf z x) →
        ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ (m : ℤ)) ∧ E z = 0 ∧
        ∀ x, hits x ⊆ T →
          (∀ p ∈ hits x, (p : ℤ) ∣ norm (value z x)) →
          (norm (value z x) ≠ 0 → log |(norm (value z x) : ℝ)| ≤ C * (Q / L)) →
          ¬sectionOf z x → ((hits x).card : ℝ) / T.card < L ^ (-(1 : ℝ) / 2) := by
  filter_upwards [unitary_coefficient_gap (d := d) ha, unitary_norm_hit_zero (C := C) hc]
    with L hgap hL
  intro Q T hQ hT hcount ι G X R _ _ _ _ E value norm sectionOf hits m n
    hbox hlist hzero hsection
  have hgap := hgap (zero_lt_one.trans hQ) n
  obtain ⟨z, hz, hb, he⟩ := unitary_coefficient_collision E hbox hlist hgap
  refine ⟨z, hz, hb, he, ?_⟩
  intro x hx hdvd hnorm havoid
  exact lt_of_not_ge fun hfrac ↦ havoid (hsection z x
    (hzero _ (hL hQ hT hx hcount hdvd hnorm hfrac)))

end Manin
