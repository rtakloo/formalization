import Manin.UnitarySlots

namespace Manin
open Real Filter Topology
open scoped Classical

noncomputable def unitaryEndpoint (γ s : ℝ) (j : ℕ) : ℝ :=
  log (2 * (2:ℝ)^j) / (⌈exp (6*γ*s)⌉₊ : ℝ)

theorem unitary_endpoint {L γ s a : ℝ} {j : ℕ}
    (hl : 0 < L) (hs : 0 ≤ s) (ha : 1 - 2*γ ≤ a)
    (hj : (2:ℝ)^(j+1) ≤ exp (L * exp (-(a*s)))) :
    unitaryEndpoint γ s j ≤ L * exp (-s) * exp (-4*γ*s) := by
  have ht : 0 < (⌈exp (6*γ*s)⌉₊ : ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  unfold unitaryEndpoint
  rw [div_le_iff₀ ht, mul_comm 2, ← pow_succ]
  apply (Real.log_le_log (by positivity) hj).trans
  rw [log_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  rw [mul_assoc L, mul_assoc L, ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hl.le

theorem unitary_endpoint_slot {L γ s a b : ℝ} {P : Set ℕ} {p : ℕ}
    (hl : 0 < L) (hs : 0 ≤ s) (ha : 1 - 2*γ ≤ a)
    (hp : p ∈ unitarySlot P L a b s) :
    ∃ j : ℕ, p ∈ unitaryWindow P ((2:ℝ)^j) ((2:ℝ)^(j+1)) ∧
      (2:ℝ)^(j+1) ≤ exp (L * exp (-(a*s))) ∧
      unitaryEndpoint γ s j ≤ L * exp (-s) * exp (-4*γ*s) := by
  obtain ⟨j,_,hj,hw⟩ := (unitary_mem_dyadic (exp_pos _)).mp hp
  exact ⟨j,hw,hj,unitary_endpoint hl hs ha hj⟩

theorem unitary_endpoint_round {L γ s a β : ℝ} {j : ℕ}
    (hl : 0 < L) (hs : 0 ≤ s) (ha : 1 - 2*γ ≤ a)
    (hf : (1+γ)*s ≤ (1-β)*log L)
    (hj : (2:ℝ)^(j+1) ≤ exp (L * exp (-(a*s)))) :
    (1 + unitaryEndpoint γ s j) / (L * exp (-((1+γ)*s)) / 2) ≤
      2 * ((L ^ β)⁻¹ + exp (-3*γ*s)) := by
  have hd : L ^ β ≤ L * exp (-((1+γ)*s)) := by
    rw [Real.rpow_def_of_pos hl, ← exp_log hl,log_exp,← exp_add,exp_le_exp]
    nlinarith
  have he : L * exp (-s) * exp (-4*γ*s) =
      exp (-3*γ*s) * (L * exp (-((1+γ)*s))) := by
    rw [mul_left_comm (exp _),mul_assoc,← exp_add,← exp_add]
    ring_nf
  rw [div_le_iff₀ (by positivity)]
  have hn := mul_le_mul_of_nonneg_left hd (inv_pos.mpr (Real.rpow_pos_of_pos hl β)).le
  rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hl β).ne'] at hn
  linarith only [hn, (unitary_endpoint hl hs ha hj).trans_eq he]

theorem unitary_endpoint_final {L γ a : ℝ} {j : ℕ}
    (hl : 1 ≤ L) (hg : 0 < γ) (hu : γ < 1/4) (ha : 1 - 2*γ ≤ a)
    (hj : (2:ℝ)^(j+1) ≤ exp (L * exp (-(a*((1-2*γ)*log L))))) :
    unitaryEndpoint γ ((1-2*γ)*log L) j ≤ L ^ (-2*γ + 8*γ^2) := by
  have hL := zero_lt_one.trans_le hl
  have hs := mul_nonneg (show 0 ≤ 1-2*γ by linarith) (log_nonneg hl)
  refine (unitary_endpoint hL hs ha hj).trans_eq ?_
  rw [Real.rpow_def_of_pos hL, ← exp_log hL,log_exp,← exp_add,← exp_add]
  ring_nf

theorem unitary_endpoint_vanish {γ a : ℝ} (hg : 0 < γ) (hu : γ < 1/4)
    (ha : 1 - 2*γ ≤ a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, (2:ℝ)^(j+1) ≤ exp (L * exp (-(a*((1-2*γ)*log L)))) →
      unitaryEndpoint γ ((1-2*γ)*log L) j < ε := by
  have hn : 0 < -(-2*γ + 8*γ^2) := by nlinarith
  have ht := tendsto_rpow_neg_atTop hn
  rw [neg_neg] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds he)] with L hl h
  exact fun _ hj => (unitary_endpoint_final hl hg hu ha hj).trans_lt h

end Manin
