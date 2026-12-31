import Manin.UnitarySlots
import Manin.UnitaryRatio

namespace Manin
open Real Filter Topology NumberField
open scoped Classical

theorem unitary_slot_mass {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ)
    {a b ε : ℝ} (hab : a < b) (hb : b < 1) (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ L : ℝ, exp s ≤ L →
      |unitaryMass (unitarySlot P L a b s) - δ * (b-a) * s| < ε := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (unitary_dyadic_mass h he)
  have ht : Tendsto (fun s : ℝ => exp ((1-b)*s)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hb))
  have hu : Tendsto (fun s : ℝ => exp ((b-a)*s)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hab))
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (tendsto_exp_atTop.eventually (eventually_ge_atTop M)),
    hu.eventually (eventually_gt_atTop (log 4 + 1))] with s hs hm hd
  intro L hL
  have hpos := (exp_pos _).trans_le hL
  let X := L * exp (-(b*s))
  let Y := L * exp (-(a*s))
  have hx : exp ((1-b)*s) ≤ X := by
    rw [sub_mul, one_mul, sub_eq_add_neg, exp_add]
    exact mul_le_mul_of_nonneg_right hL (exp_pos _).le
  have hx1 : 1 ≤ X := le_trans hs hx
  have hx0 : 0 < X := zero_lt_one.trans_le hx1
  have hy : Y = exp ((b-a)*s) * X := by
    unfold X Y
    rw [mul_left_comm, ← exp_add]
    ring_nf
  have h4 : 4 * exp X < exp Y := by
    rw [← exp_log (show (0:ℝ) < 4 by norm_num), ← exp_add, exp_lt_exp, hy]
    have hlog : 0 < log 4 := log_pos (by norm_num)
    nlinarith
  have H := hM (exp X) (le_trans hm (exp_le_exp.mpr hx)) (exp Y) h4
  rw [log_exp, log_exp, hy, mul_div_cancel_right₀ _ hx0.ne', log_exp, ← mul_assoc δ (b-a) s] at H
  rw [← hy] at H
  exact H

theorem unitary_slot_uniform {ι : Type} [Fintype ι] {P : Set ℕ} {δ : ℝ}
    (h : UnitaryPrimeEstimate P δ) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s₀ : ℝ in atTop, ∀ i : ι, ∀ s L : ℝ, s₀ ≤ s → exp s ≤ L →
      |unitaryMass (unitarySlot P L (a i) (b i) s) - δ * (b i-a i) * s| < ε := by
  have ht := Filter.eventually_all.mpr (fun i => unitary_slot_mass h (hab i) (hb i) he)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ht
  filter_upwards [eventually_ge_atTop M] with x hx
  exact fun i s L hs hl => hM s (hx.trans hs) i L hl

theorem unitary_split_slot_size (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    {a b : ℝ} (hab : a < b) (hb : b < 1) :
    let c := (Module.finrank ℚ E : ℝ)⁻¹ * (b-a)
    0 < c ∧ ∀ᶠ s : ℝ in atTop, ∀ L : ℝ, exp s ≤ L →
      unitaryMass (unitarySlot (unitarySplit E \ (F : Set ℕ)) L a b s) ∈
        Set.Icc (c * s / 2) (2 * c * s) := by
  let c := (Module.finrank ℚ E : ℝ)⁻¹ * (b-a)
  have hc : 0 < c := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)) (sub_pos.mpr hab)
  refine ⟨hc, ?_⟩
  filter_upwards [unitary_slot_mass (unitary_exclude_estimate (unitary_split_estimate ht E) F)
    hab hb zero_lt_one, eventually_ge_atTop (2/c)] with s hs hs'
  intro L hl
  have H := abs_lt.mp (hs L hl)
  have h2 := (div_le_iff₀ hc).mp hs'
  unfold c at h2
  constructor <;> linarith

theorem unitary_interval_lower {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ)
    (hd : 0 < δ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ R : ℝ in atTop, δ * (b-a) / 2 * (R / log R) <
      ((unitaryWindow P (a*R) (b*R)).card : ℝ) := by
  have H := unitary_window_ratio h ha hab
  filter_upwards [H.eventually (eventually_gt_nhds (half_lt_self (mul_pos hd (sub_pos.mpr hab)))),
    eventually_gt_atTop (1 : ℝ)] with R hR hr
  have hp := log_pos hr
  have hr0 : 0 < R := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ hp]
  exact (lt_div_iff₀ hr0).mp hR

theorem unitary_twice_uniform {W : Finset ℕ} {R : ℝ} (hr : 0 < R)
    (hW : ∀ p ∈ W, R ≤ (p : ℝ) ∧ (p : ℝ) < 2*R) {p : ℕ} (hp : p ∈ W) :
    (p : ℝ)⁻¹ / unitaryMass W ≤ 2 / (W.card : ℝ) := by
  have h₁ := (hW p hp).1
  have hc : 0 < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p,hp⟩)
  have hm : (W.card : ℝ) * (2*R)⁻¹ ≤ unitaryMass W := by
    rw [unitaryMass, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq => ?_
    simpa only [one_div] using one_div_le_one_div_of_le (hr.trans_le (hW q hq).1) (hW q hq).2.le
  have hm' : 0 < unitaryMass W := lt_of_lt_of_le (by positivity) hm
  rw [div_le_div_iff₀ hm' hc]
  calc
    _ ≤ R⁻¹ * W.card := mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hr h₁) hc.le
    _ = 2 * ((W.card : ℝ) * (2*R)⁻¹) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

end Manin
