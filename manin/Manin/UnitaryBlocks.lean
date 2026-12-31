import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §33. Block zero is the last slot. The remaining blocks are indexed
from bottom to top, so the manuscript's block one has index N here. -/

namespace Manin

open Real Filter Topology

noncomputable def unitaryBlockWidth (N : ℕ) : ℝ :=
  1 / (2000 * ((N : ℝ) + 1)^2)

noncomputable def unitaryBlockStart (N j : ℕ) : ℝ :=
  unitaryBlockWidth N + j * (unitaryBlockWidth N + 20 * ((N : ℝ) + 1) * unitaryBlockWidth N)

theorem unitary_gamma_pos (N : ℕ) : 0 < unitaryBlockWidth N := by
  unfold unitaryBlockWidth
  positivity

theorem unitary_last_block (N : ℕ) :
    unitaryBlockStart N 0 = unitaryBlockWidth N ∧
    unitaryBlockStart N 0 + unitaryBlockWidth N = 2 * unitaryBlockWidth N := by
  simp [unitaryBlockStart, two_mul]

theorem unitary_block_bounds {N j : ℕ} (hj : j ≤ N) :
    0 < unitaryBlockStart N j ∧ unitaryBlockStart N j < unitaryBlockStart N j + unitaryBlockWidth N ∧
    unitaryBlockStart N j + unitaryBlockWidth N < 1 / 10 := by
  have hg := unitary_gamma_pos N
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  unfold unitaryBlockStart
  refine ⟨by positivity, lt_add_of_pos_right _ hg, ?_⟩
  calc
    _ ≤ unitaryBlockWidth N + N * (unitaryBlockWidth N + 20 * ((N : ℝ) + 1) * unitaryBlockWidth N) +
        unitaryBlockWidth N := by gcongr
    _ < 1 / 10 := by
      unfold unitaryBlockWidth
      field_simp
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg (N : ℝ)]

theorem unitary_block_gap (N : ℕ) {i j : ℕ} (hij : i < j) :
    unitaryBlockStart N i + unitaryBlockWidth N + 20 * ((N : ℝ) + 1) * unitaryBlockWidth N ≤
      unitaryBlockStart N j := by
  have hg := unitary_gamma_pos N
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  have ht := mul_le_mul_of_nonneg_right hij'
    (show 0 ≤ unitaryBlockWidth N + 20 * ((N : ℝ) + 1) * unitaryBlockWidth N by positivity)
  unfold unitaryBlockStart
  linarith

/-- Equal widths and gaps give a closed interval strictly inside the
block for each slot, with the order prescribed by the finite index. -/
theorem unitary_block_slots (N j m : ℕ) :
    ∃ l r : Fin m → ℝ,
      (∀ i, unitaryBlockStart N j < l i ∧ l i < r i ∧
        r i < unitaryBlockStart N j + unitaryBlockWidth N) ∧
      (∀ i k, i < k → r i < l k) ∧
      Pairwise (fun i k => Disjoint (Set.Icc (l i) (r i)) (Set.Icc (l k) (r k))) := by
  let w := unitaryBlockWidth N / (2 * (m : ℝ) + 1)
  have hg := unitary_gamma_pos N
  have hw : 0 < w := by unfold w; positivity
  have he : (2 * (m : ℝ) + 1) * w = unitaryBlockWidth N :=
    mul_div_cancel₀ _ (by positivity)
  let l (i : Fin m) := unitaryBlockStart N j + (2 * (i.val : ℝ) + 1) * w
  let r (i : Fin m) := unitaryBlockStart N j + (2 * (i.val : ℝ) + 2) * w
  have ht (i k : Fin m) (hik : i < k) : r i < l k := by
    have h : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hik
    unfold l r
    linarith [mul_le_mul_of_nonneg_right h hw.le]
  refine ⟨l, r, ?_, ht, ?_⟩
  · intro i
    have h : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    unfold l r
    refine ⟨lt_add_of_pos_right _ (by positivity), by linarith, ?_⟩
    linarith [mul_le_mul_of_nonneg_right h hw.le]
  · intro i k hik
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne hik with h | h
    · exact not_le.mpr (ht i k h) (hy.1.trans hx.2)
    · exact not_le.mpr (ht k i h) (hx.1.trans hy.2)

/-- The ceiling in T(s) costs at most a fixed factor in each of the
N powers, leaving exponential decay from the block separation. -/
theorem unitary_block_decay (N : ℕ) :
    Tendsto (fun s : ℝ =>
      (1 + (⌈exp (6 * unitaryBlockWidth N * s)⌉₊ : ℝ)^N) *
        exp (-20 * ((N : ℝ) + 1) * unitaryBlockWidth N * s)) atTop (𝓝 0) := by
  let c := (14 * (N : ℝ) + 20) * unitaryBlockWidth N
  have hg := unitary_gamma_pos N
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun s : ℝ => c * s) atTop atTop := tendsto_id.const_mul_atTop hc
  have hl := (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (1 + (2 : ℝ)^N)
  rw [mul_zero] at hl
  refine squeeze_zero' (.of_forall fun s => by positivity) ?_ hl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  let y := exp (6 * unitaryBlockWidth N * s)
  have hy : 1 ≤ y := one_le_exp_iff.mpr (by positivity)
  have hy' : (⌈y⌉₊ : ℝ) ≤ 2 * y := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y)]
  have hp : 1 + (⌈y⌉₊ : ℝ)^N ≤ (1 + (2 : ℝ)^N) * y^N := by
    rw [add_mul, one_mul, ← mul_pow]
    exact add_le_add (one_le_pow₀ hy) (pow_le_pow_left₀ (by positivity) hy' _)
  simp only [Function.comp_apply]
  refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans_eq ?_
  unfold y c
  rw [mul_assoc, ← exp_nat_mul, ← exp_add]
  congr 2
  ring

end Manin
