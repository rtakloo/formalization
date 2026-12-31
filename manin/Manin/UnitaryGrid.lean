import Manin.UnitaryLeast
import Manin.UnitaryDeletion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Manin
open Real Filter Topology Asymptotics
open scoped Classical

variable {β : ℝ} (hb : 0 < β) (hu : β < 1)

private theorem select_rounds {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : u < v) :
    ∃ m : ℕ, ∃ s : ℝ, u/r < s ∧ s ≤ u ∧ s*r^m = v := by
  have hr' := zero_lt_one.trans hr
  have he : ∃ n : ℕ, v/u ≤ r^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v/u) hr
    exact ⟨n,hn.le⟩
  let m := Nat.find he
  have hm : v/u ≤ r^m := Nat.find_spec he
  have hm' : 0 < m := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,pow_zero,div_le_iff₀ hu,one_mul] at hm
    exact not_le.mpr hv hm
  have hh : r^(m-1) < v/u := lt_of_not_ge (Nat.find_min he (show m-1 < m by omega))
  refine ⟨m,v/r^m,?_,?_,div_mul_cancel₀ _ (by positivity)⟩
  · rw [div_lt_div_iff₀ hr' (by positivity)]
    have he' : r^m = r^(m-1)*r := by rw [← pow_succ,Nat.sub_add_cancel hm']
    rw [he',← mul_assoc,mul_comm u]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hu).mp hh) hr'
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hu).mp hm

include hb hu in
theorem unitary_grid {u : ℝ → ℝ} (ht : Tendsto u atTop atTop)
    (ho : u =o[atTop] log) :
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ), Tendsto s atTop atTop ∧
      ∀ᶠ L in atTop, u L / (1+β/2) < s L ∧ s L ≤ u L ∧
        s L * (1+β/2)^(m L) = (1-β)*log L ∧
        (m L : ℝ) ≤ log (log L) / log (1+β/2) := by
  let r := 1+β/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hr' := zero_lt_one.trans hr
  have hf : ∀ᶠ L in atTop, ∃ m : ℕ, ∃ s : ℝ, u L/r < s ∧ s ≤ u L ∧
      s*r^m = (1-β)*log L := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop (1:ℝ),
      ho.bound (half_pos (sub_pos.mpr hu))] with L hl hl' he
    rw [Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (log_pos hl').le] at he
    exact select_rounds hr hl (he.trans_lt (mul_lt_mul_of_pos_right
      (half_lt_self (sub_pos.mpr hu)) (log_pos hl')))
  obtain ⟨M,hM⟩ := eventually_atTop.mp hf
  choose m s hs using fun L => hM (max L M) (le_max_right _ _)
  have h : ∀ᶠ L in atTop, u L/r < s L ∧ s L ≤ u L ∧ s L*r^(m L) = (1-β)*log L := by
    filter_upwards [eventually_ge_atTop M] with L hl
    simpa only [max_eq_left hl] using hs L
  have htop : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [h,ht.eventually (eventually_ge_atTop (t*r))] with L he hl
    exact ((le_div_iff₀ hr').mpr hl).trans he.1.le
  refine ⟨m,s,htop,?_⟩
  filter_upwards [h,htop.eventually (eventually_ge_atTop 1),eventually_gt_atTop (1:ℝ)]
    with L he hs' hl
  refine ⟨he.1,he.2.1,he.2.2,(le_div_iff₀ (log_pos hr)).mpr ?_⟩
  change (m L : ℝ) * log r ≤ _
  rw [← log_pow]
  apply log_le_log (by positivity)
  exact (le_mul_of_one_le_left (by positivity) hs').trans
    (he.2.2.trans_le (mul_le_of_le_one_left (log_pos hl).le (by linarith)))

private theorem count_power {m : ℝ → ℕ} {r t : ℝ} (hr : 1 < r)
    (ht : 0 < t) (hm : ∀ᶠ L in atTop, (m L : ℝ) ≤ log (log L) / log r) :
    Tendsto (fun L : ℝ => (m L : ℝ) * L ^ (-t)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero
  have hr' := log_pos hr
  have hu := h.div_const (log r)
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    positivity
  · filter_upwards [hm,eventually_gt_atTop (1:ℝ)] with L hL hl
    have hl' := zero_lt_one.trans hl
    have h' := hL.trans (div_le_div_of_nonneg_right
      ((log_le_sub_one_of_pos (log_pos hl)).trans (sub_le_self _ zero_le_one)) hr'.le)
    rw [rpow_neg hl'.le,← div_eq_mul_inv,div_right_comm (log L)]
    exact div_le_div_of_nonneg_right h' (by positivity)

include hb in
theorem unitary_round_error {s : ℝ → ℝ} (hs : Tendsto s atTop atTop) (m : ℝ → ℕ)
    (hm : ∀ᶠ L in atTop, (m L : ℝ) ≤ log (log L) / log (1+β/2)) :
    Tendsto (fun L : ℝ => (m L : ℝ) * (L ^ (-(1/2:ℝ)) + L ^ (-β)) +
      ∑ k ∈ Finset.range (m L), exp (-3*(β/2)*(s L*(1+β/2)^k))) atTop (𝓝 0) := by
  have hr : 1 < 1+β/2 := by linarith
  have he : Tendsto (fun L => ∑ k ∈ Finset.range (m L),
      exp (-3*(β/2)*(s L*(1+β/2)^k))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have htop := hs.const_mul_atTop (show 0 < 3*(β/2)/0.9 by positivity)
    filter_upwards [htop.eventually (unitary_round_exp hr hε)] with L h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ => (exp_pos _).le)]
    convert h (m L) using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ring
  have hp := ((count_power hr (by norm_num : (0:ℝ) < 1/2) hm).add (count_power hr hb hm)).add he
  simpa only [mul_add,add_zero] using hp

include hb in
theorem unitary_grid_admissible {L s : ℝ} {m : ℕ} (hl : 1 < L) (hs : 0 < s)
    (he : s*(1+β/2)^m = (1-β)*log L) (k : ℕ) (hk : k ≤ m) :
    exp (s*(1+β/2)^k) ≤ L ∧ s*(1+β/2)^k ≤ (1-β)*log L := by
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (show 1 ≤ 1+β/2 by linarith) hk) hs.le).trans_eq he
  exact ⟨(exp_le_exp.mpr (h.trans (mul_le_of_le_one_left (log_pos hl).le
    (by linarith)))).trans_eq (exp_log (zero_lt_one.trans hl)),h⟩

include hb in
theorem unitary_grid_slots {ι : Type} [Fintype ι] {E : Type} [Field E] [NumberField E]
    [IsGalois ℚ E] {F : Finset ℕ} {a b : ι → ℝ}
    (hslots : UnitarySlotControl E F a b (1+β/2)) (ha : ∀ i, 9/10 ≤ a i)
    {h : ℕ} (hh : 1+β/2 < 0.9*(1+β/2)^h)
    {s : ℝ → ℝ} (hs : Tendsto s atTop atTop) (m : ℝ → ℕ)
    (he : ∀ᶠ L in atTop, s L*(1+β/2)^(m L) = (1-β)*log L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop,
      let W := fun k i => unitarySlot (unitarySplit E \ (F : Set ℕ)) L (a i) (b i)
        (s L*(1+β/2)^k)
      (∀ k < m L, ∀ i, (W k i).Nonempty ∧ L ^ β ≤ log (unitaryLeast (W k i))) ∧
      (∑ k ∈ Finset.range (m L), ∑ i, (unitaryMass (W k i))⁻¹) < ε ∧
      (∑ k ∈ Finset.range (m L), ∑ i, (unitaryLeast (W k i) : ℝ)⁻¹) < ε ∧
      ∀ (k : ℕ) (p : ℕ → ι → ℕ), (∀ j < m L, ∀ i, p j i ∈ W j i) →
        (∑ j ∈ Finset.Ico (k+h) (m L), ∑ i, log (p j i : ℝ)) <
          ε * (L * exp (-(s L * (1+β/2)^(k+1)))) := by
  obtain ⟨C,_,hc⟩ := hslots
  have ht := (tendsto_const_nhds (x := C)).div_atTop hs
  have hd := unitary_deletion_small (by linarith : 1 < 1+β/2) hh hε
    (unitarySplit E \ (F : Set ℕ)) a b ha
  filter_upwards [he,hs.eventually hc,hs.eventually hd,ht.eventually (gt_mem_nhds hε),
    hs.eventually (eventually_gt_atTop 0),eventually_gt_atTop (1:ℝ)] with L he' hc' hd' ht' hs' hl
  obtain ⟨h₁,h₂,h₃⟩ := hc' (m L) L β fun k hk =>
    unitary_grid_admissible hb hl hs' he' k hk.le
  exact ⟨h₁,h₂.trans_lt ht',h₃.trans_lt ht',fun k => hd' (m L) k L (zero_lt_one.trans hl)⟩

end Manin
