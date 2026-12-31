import Manin.UnitaryCost
import Manin.UnitarySlots

/-! §33. The endpoints of a complete dyadic block satisfy the bounds
of the original slot after any shrinking. Block 0 is the last slot,
and manuscript block b has increasing index N+1-b. -/

namespace Manin

open Real Filter

/-- A retained dyadic interval [Q,2Q), in the a = 1-u coordinates of
unitarySlot. Both endpoints must fit in the shrunken range. -/
def UnitaryFullScale (N j : ℕ) (L s Q : ℝ) : Prop :=
  ∃ (i : ℕ) (a b : ℝ), Q = (2 : ℝ)^i ∧
    1 - (unitaryBlockStart N j + unitaryBlockWidth N) ≤ a ∧ a < b ∧
    b ≤ 1 - unitaryBlockStart N j ∧
    exp (L * exp (-(b*s))) ≤ Q ∧ 2 * Q ≤ exp (L * exp (-(a*s)))

variable {N j : ℕ} {L s Q : ℝ}

theorem unitary_scale_of_slot {P : Set ℕ} {a b : ℝ} {p : ℕ}
    (ha : 1 - (unitaryBlockStart N j + unitaryBlockWidth N) ≤ a) (hab : a < b)
    (hb : b ≤ 1 - unitaryBlockStart N j) (hp : p ∈ unitarySlot P L a b s) :
    ∃ Q, UnitaryFullScale N j L s Q ∧ p ∈ unitaryWindow P Q (2*Q) := by
  obtain ⟨i, hlo, hhi, hm⟩ := (unitary_mem_dyadic (exp_pos _)).mp hp
  rw [pow_succ'] at hhi hm
  exact ⟨_, ⟨i, a, b, rfl, ha, hab, hb, hlo, hhi⟩, hm⟩

theorem unitary_scale_bounds (hL : 0 < L) (hs : 0 ≤ s) (hq : UnitaryFullScale N j L s Q) :
    L * exp (-s) * exp (unitaryBlockStart N j * s) ≤ log Q ∧
    log (2*Q) ≤ L * exp (-s) * exp ((unitaryBlockStart N j + unitaryBlockWidth N) * s) := by
  obtain ⟨i, a, b, rfl, ha, _, hb, hlo, hhi⟩ := hq
  have hp : 0 < (2 : ℝ)^i := by positivity
  constructor
  · rw [mul_assoc, ← exp_add]
    refine le_trans ?_ ((le_log_iff_exp_le hp).mpr hlo)
    apply mul_le_mul_of_nonneg_left _ hL.le
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hb hs]
  · rw [mul_assoc, ← exp_add]
    refine ((log_le_iff_le_exp (by positivity)).mpr hhi).trans ?_
    apply mul_le_mul_of_nonneg_left _ hL.le
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ha hs]

theorem unitary_scale_gap {i : ℕ} {R : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hij : i < j)
    (hq : UnitaryFullScale N i L s Q) (hr : UnitaryFullScale N j L s R) :
    log (2*Q) ≤ exp (-20 * ((N : ℝ)+1) * unitaryBlockWidth N * s) * log R := by
  refine (unitary_scale_bounds hL hs hq).2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unitary_scale_bounds hL hs hr).1 (exp_pos _).le)
  rw [mul_left_comm (exp _) (L * exp (-s)) _, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hL (exp_pos _)).le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (unitary_block_gap N hij) hs]

private theorem scale_pos (hL : 0 < L) (hs : 0 ≤ s) (hq : UnitaryFullScale N j L s Q) :
    0 < log Q :=
  (mul_pos (mul_pos hL (exp_pos _)) (exp_pos _)).trans_le (unitary_scale_bounds hL hs hq).1

/-- Uniform in all blocks and all shrinkings. The cost of block i is
bounded by C times the log of the upper dyadic endpoint at its largest scale. -/
theorem unitary_scale_cost (N : ℕ) (C : ℝ) (hc : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      let T := (⌈exp (6 * unitaryBlockWidth N * s)⌉₊ : ℝ)
      ∀ (L Q R : ℝ) (b : ℕ) (U : ℕ → ℝ), 0 < L → b ∈ Finset.Icc 1 N →
        UnitaryFullScale N 0 L s Q → UnitaryFullScale N (N+1-b) L s R →
        (∀ i ∈ Finset.Ioc b N, 0 ≤ U i) →
        (∀ i ∈ Finset.Ioc b N, ∃ M, UnitaryFullScale N (N+1-i) L s M ∧ U i ≤ C * log (2*M)) →
        |(log Q + T * (∑ i ∈ Finset.Ioc b N, (1+T)^(i-b-1) * U i)) / log R| ≤ ε := by
  filter_upwards [unitary_cost N C hc he, eventually_ge_atTop (0 : ℝ)] with s ht hs
  intro T L Q R b U hL hb hq hr hn hu
  have ht' : 0 ≤ T := Nat.cast_nonneg _
  have hsum : 0 ≤ ∑ i ∈ Finset.Ioc b N, (1+T)^(i-b-1) * U i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (hn i hi)
  have hposR := scale_pos hL hs hr
  have hposQ := scale_pos hL hs hq
  rw [abs_of_nonneg (div_nonneg (add_nonneg hposQ.le (mul_nonneg ht' hsum)) hposR.le),
    div_le_iff₀ hposR]
  obtain ⟨_, hb'⟩ := Finset.mem_Icc.mp hb
  refine ht b (log Q) (log R) U (scale_pos hL hs hq).le (scale_pos hL hs hr) ?_ ?_
  · have hpos : 0 < Q := by obtain ⟨i, _, _, rfl, _⟩ := hq; positivity
    exact (log_le_log hpos (by linarith : Q ≤ 2 * Q)).trans
      (unitary_scale_gap hL hs (by omega : 0 < N+1-b) hq hr)
  · intro i hi
    obtain ⟨M, hm, hm'⟩ := hu i hi
    obtain ⟨hbi, hiN⟩ := Finset.mem_Ioc.mp hi
    rw [mul_assoc]
    exact hm'.trans (mul_le_mul_of_nonneg_left
      (unitary_scale_gap hL hs (by omega : N+1-i < N+1-b) hm hr) hc.le)

end Manin
