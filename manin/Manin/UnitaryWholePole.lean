import Manin.UnitaryNormHits
import Mathlib.Algebra.Order.Floor.Semiring

/-! Provisional A148. arXiv:2612.37749v1, §28, lines 6505–6549 and 6670–6693.
Fix the residual data and one class of insertions. The pole order and exceptional
integer are fixed before summing over the chosen slot. The local comparison,
the cleared norm bounds and the pole contact estimate are inputs. -/

namespace Manin

open Finset Real
open scoped Classical

/-- Integrality of the translated vector gives `0 ≤ a + v`. If the scalar
has positive order, the selected prime divides the norm of a cleared entry. -/
theorem unitary_whole_pole_strict {k a v D : ℤ} {p : ℕ} (hk : 0 < k)
    (hint : 0 ≤ a + v) (hdvd : 1 ≤ a → (p : ℤ) ∣ D) (hne : D ≠ 0)
    (hsize : |D| < (p : ℤ)) : -k < v := by
  by_contra h
  have hd : p ∣ D.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hdvd (by omega)))
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
  rw [← Int.natCast_natAbs] at hsize
  exact (not_le_of_gt hsize) (Nat.cast_le.mpr hle)

/-- The prime weights and the conditional coset weights are the original
probabilities. The witness event is tested on the full coset space. -/
structure UnitaryWholePoleSlot (X : Type) where
  primes : Finset ℕ
  cosets : ℕ → Finset X
  weight : ℕ → ℝ
  contact : ℕ → X → ℝ
  witness : ℕ → X → Prop
  minimum : ℕ → X → ℤ
  order : ℤ
  exceptional : ℤ
  weight_nonneg : ∀ p ∈ primes, 0 ≤ weight p
  weight_sum : ∑ p ∈ primes, weight p = 1
  contact_nonneg : ∀ p ∈ primes, ∀ x ∈ cosets p, 0 ≤ contact p x
  contact_sum : ∀ p ∈ primes, ∑ x ∈ cosets p, contact p x = 1

variable {X : Type}

/-- Mass of the witness event at fixed residual data and class. -/
noncomputable def unitaryWholePoleMass (S : UnitaryWholePoleSlot X) : ℝ :=
  ∑ p ∈ S.primes, S.weight p * ∑ x ∈ (S.cosets p).filter (S.witness p), S.contact p x

/-- Local inputs for a fixed line. The scalar order and cleared norm may
depend on the witness. The exceptional integer is common to the entire slot. -/
def UnitaryWholePoleInputs (S : UnitaryWholePoleSlot X) (B R M C K : ℝ) : Prop :=
  (∀ p ∈ S.primes, p.Prime ∧ R ≤ (p : ℝ) ∧ (p : ℝ) < 2 * R) ∧
  (∀ p ∈ S.primes, S.weight p ≤ M) ∧
  0 < S.order ∧ S.exceptional ≠ 0 ∧ log |(S.exceptional : ℝ)| ≤ C * log B ∧
  (∀ p ∈ S.primes, ∀ x ∈ S.cosets p, S.witness p x →
    ∃ a D : ℤ, 0 ≤ a + S.minimum p x ∧ (1 ≤ a → (p : ℤ) ∣ D) ∧
      D ≠ 0 ∧ |D| < (p : ℤ)) ∧
  ∀ p ∈ S.primes, ¬(p : ℤ) ∣ S.exceptional →
    (∑ x ∈ (S.cosets p).filter (fun x ↦ -S.order < S.minimum p x), S.contact p x) ≤
      K / (p : ℝ)

/-- Charge the full conditional mass at prime divisors of the exceptional
integer. On the other primes the strict pole event costs at most `K / p`. -/
theorem unitary_whole_pole_slot (S : UnitaryWholePoleSlot X) {B R M C K : ℝ}
    (hR : 2 ≤ R) (hM : 0 ≤ M) (hK : 0 ≤ K) (h : UnitaryWholePoleInputs S B R M C K) :
    unitaryWholePoleMass S ≤ M * (C * log B / log R + 2 * K) := by
  obtain ⟨hT, hcap, hk, hN, hlog, hw, hpole⟩ := h
  have hR' : 1 < R := by linarith
  have hpos := zero_lt_one.trans hR'
  let bad := fun p : ℕ ↦ (p : ℤ) ∣ S.exceptional
  have hbad : ((S.primes.filter bad).card : ℝ) ≤ C * log B / log R :=
    (unitary_norm_hit_card hR' hT (filter_subset _ _) hN
      (fun _ hp ↦ (mem_filter.mp hp).2)).trans
      (div_le_div_of_nonneg_right hlog (log_pos hR').le)
  have hcount : (S.primes.card : ℝ) ≤ 2 * R := by
    have hsub : S.primes ⊆ Ico ⌈R⌉₊ ⌈2 * R⌉₊ := by
      intro p hp
      exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (hT p hp).2.1, Nat.lt_ceil.mpr (hT p hp).2.2⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith : R ≤ 2 * R))]
    linarith [Nat.le_ceil R, Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * R)]
  let f := fun p ↦ S.weight p * ∑ x ∈ (S.cosets p).filter (S.witness p), S.contact p x
  have hbound (p) (hp : p ∈ S.primes) : f p ≤ (if bad p then M else 0) + M * (K / R) := by
    by_cases hb : bad p
    · rw [if_pos hb]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have hmass := sum_le_sum_of_subset_of_nonneg (filter_subset (S.witness p) (S.cosets p))
        (fun x hx _ ↦ S.contact_nonneg p hp x hx)
      rw [S.contact_sum p hp] at hmass
      exact (mul_le_of_le_one_right (S.weight_nonneg p hp) hmass).trans (hcap p hp)
    · rw [if_neg hb, zero_add]
      have hs : (S.cosets p).filter (S.witness p) ⊆
          (S.cosets p).filter (fun x ↦ -S.order < S.minimum p x) := by
        intro x hx
        obtain ⟨hx, he⟩ := mem_filter.mp hx
        obtain ⟨a, D, hi, hd, hn, hz⟩ := hw p hp x hx he
        exact mem_filter.mpr ⟨hx, unitary_whole_pole_strict hk hi hd hn hz⟩
      have hmass := sum_le_sum_of_subset_of_nonneg hs
        (fun x hx _ ↦ S.contact_nonneg p hp x (mem_filter.mp hx).1)
      exact mul_le_mul (hcap p hp)
        (hmass.trans ((hpole p hp hb).trans (div_le_div_of_nonneg_left hK hpos (hT p hp).2.1)))
        (sum_nonneg fun x hx ↦ S.contact_nonneg p hp x (mem_filter.mp hx).1) hM
  refine (sum_le_sum hbound).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  calc
    _ ≤ C * log B / log R * M + 2 * R * (M * (K / R)) :=
      add_le_add (mul_le_mul_of_nonneg_right hbad hM)
        (mul_le_mul_of_nonneg_right hcount (by positivity))
    _ = _ := by
      field_simp
      ring

/-- Sum over the bounded list of slot and class pairs. Each slot may have
its own scale and its own exceptional integer. The two eighth-power losses
come from the prime weight cap and the bound on `log B`. -/
theorem unitary_whole_pole_classes {I : Type} (J : Finset I) (S : I → UnitaryWholePoleSlot X)
    (R : I → ℝ) {B Rstar C K A : ℝ} (hstar : 2 ≤ Rstar) (hB : log B ≤ Rstar ^ (1 / 8 : ℝ))
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hcard : (J.card : ℝ) ≤ A)
    (hscale : ∀ i ∈ J, Rstar ≤ R i)
    (hslot : ∀ i ∈ J, UnitaryWholePoleInputs (S i) B (R i) ((R i) ^ (-(7 : ℝ) / 8)) C K) :
    (∑ i ∈ J, unitaryWholePoleMass (S i)) ≤
      A * (C / log 2 + 2 * K) * Rstar ^ (-(3 : ℝ) / 4) := by
  have hs := zero_lt_two.trans_le hstar
  have hlog := log_pos (by norm_num : (1 : ℝ) < 2)
  have hpow : 1 ≤ Rstar ^ (1 / 8 : ℝ) :=
    one_le_rpow (by linarith) (by norm_num)
  have hsingle (i) (hi : i ∈ J) : unitaryWholePoleMass (S i) ≤
      (C / log 2 + 2 * K) * Rstar ^ (-(3 : ℝ) / 4) := by
    have hr := hstar.trans (hscale i hi)
    have hr' := zero_lt_two.trans_le hr
    have hnum : C * log B / log (R i) ≤ C / log 2 * Rstar ^ (1 / 8 : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hC)
        (hlog.trans_le (log_le_log zero_lt_two hr)).le).trans
        (div_le_div_of_nonneg_left (by positivity) hlog (log_le_log zero_lt_two hr))
    calc
      _ ≤ (R i) ^ (-(7 : ℝ) / 8) * (C * log B / log (R i) + 2 * K) :=
        unitary_whole_pole_slot (S i) hr (by positivity) hK (hslot i hi)
      _ ≤ (R i) ^ (-(7 : ℝ) / 8) * ((C / log 2 + 2 * K) * Rstar ^ (1 / 8 : ℝ)) := by
        rw [add_mul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add hnum (le_mul_of_one_le_right (by positivity) hpow)) (by positivity)
      _ ≤ Rstar ^ (-(7 : ℝ) / 8) * ((C / log 2 + 2 * K) * Rstar ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_nonpos hs (hscale i hi) (by norm_num)) (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← rpow_add hs, show -(7 : ℝ) / 8 + 1 / 8 = -3 / 4 by norm_num,
          mul_comm]
  refine (sum_le_sum hsingle).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end Manin
