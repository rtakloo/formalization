import Manin.UnitarySlotMass
import Manin.UnitaryRounds

namespace Manin
open Filter Real Finset Topology
open scoped Classical

noncomputable def unitaryLeast (W : Finset ℕ) : ℕ :=
  if h : W.Nonempty then W.min' h else 0

theorem unitary_least_slot {P : Set ℕ} {L a b s β : ℝ}
    (hm : 0 < unitaryMass (unitarySlot P L a b s))
    (hl : exp s ≤ L) (hs : 0 < s) (hf : s ≤ (1-β) * log L)
    (ha : 9/10 ≤ a) (hb : b < 1) :
    let W := unitarySlot P L a b s
    W.Nonempty ∧ unitaryLeast W ∈ W ∧ L ^ β ≤ log (unitaryLeast W) ∧
      (1-b) * s ≤ (unitaryLeast W : ℝ) := by
  intro W
  have hw : W.Nonempty := by
    by_contra he
    change 0 < unitaryMass W at hm
    simp [unitaryMass,Finset.not_nonempty_iff_eq_empty.mp he] at hm
  have hp : unitaryLeast W ∈ W := by
    rw [unitaryLeast,dif_pos hw]
    exact min'_mem W hw
  have hL := (exp_pos _).trans_le hl
  have hx := (unitary_slot_scale hp hL hs.le hf ha hb.le).1
  have hpos : 0 < (unitaryLeast W : ℝ) := by
    by_contra! he
    have hz := le_antisymm he (Nat.cast_nonneg _)
    rw [hz,log_zero] at hx
    exact not_le.mpr (Real.rpow_pos_of_pos hL β) hx
  refine ⟨hw,hp,hx,?_⟩
  have hu : exp ((1-b)*s) ≤ L * exp (-(b*s)) := by
    rw [sub_mul,one_mul,sub_eq_add_neg,exp_add]
    exact mul_le_mul_of_nonneg_right hl (exp_pos _).le
  linarith only [add_one_le_exp ((1-b)*s),hu,(unitary_slot_bounds hp).2.1,
    log_le_sub_one_of_pos hpos]

variable {ι : Type} [Fintype ι]

def UnitarySlotControl
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    (a b : ι → ℝ) (r : ℝ) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (L β : ℝ),
      (∀ k < m, exp (s*r^k) ≤ L ∧ s*r^k ≤ (1-β)*log L) →
      let W := fun k i => unitarySlot (unitarySplit E \ (F : Set ℕ)) L (a i) (b i) (s*r^k)
      (∀ k < m, ∀ i, (W k i).Nonempty ∧ L ^ β ≤ log (unitaryLeast (W k i))) ∧
      (∑ k ∈ range m, ∑ i, (unitaryMass (W k i))⁻¹) ≤ C / s ∧
      (∑ k ∈ range m, ∑ i, (unitaryLeast (W k i) : ℝ)⁻¹) ≤ C / s

theorem unitary_slot_reciprocals (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    (a b : ι → ℝ) (ha : ∀ i, 9/10 ≤ a i) (hab : ∀ i, a i < b i)
    (hb : ∀ i, b i < 1) {r : ℝ} (hr : 1 < r) :
    UnitarySlotControl E F a b r := by
  let c := fun i => (Module.finrank ℚ E : ℝ)⁻¹ * (b i - a i)
  have hc : ∀ i, 0 < c i := fun i => (unitary_split_slot_size ht E F (hab i) (hb i)).1
  let u := fun i => min (c i / 2) (1 - b i)
  have hu : ∀ i, 0 < u i := fun i => lt_min (half_pos (hc i)) (sub_pos.mpr (hb i))
  let A := ∑ i, (u i)⁻¹
  have hA : 0 ≤ A := sum_nonneg fun i _ => (inv_pos.mpr (hu i)).le
  have hr' : 0 < 1-r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  refine ⟨A * (1-r⁻¹)⁻¹, by positivity, ?_⟩
  have hev := Filter.eventually_all.mpr (fun i =>
    (unitary_split_slot_size ht E F (hab i) (hb i)).2)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (0:ℝ)] with s hms hs
  intro m L β h W
  have he (k : ℕ) (hk : k < m) (i : ι) :
      (W k i).Nonempty ∧ L ^ β ≤ log (unitaryLeast (W k i)) ∧
      u i * (s*r^k) ≤ unitaryMass (W k i) ∧ u i * (s*r^k) ≤ (unitaryLeast (W k i) : ℝ) := by
    have hs' := le_mul_of_one_le_right hs.le (one_le_pow₀ hr.le (n := k))
    have hsk := hs.trans_le hs'
    have hm : c i * (s*r^k) / 2 ≤ unitaryMass (W k i) :=
      (hM _ (hms.trans hs') i L (h k hk).1).1
    have hl : u i * (s*r^k) ≤ unitaryMass (W k i) := by
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hsk.le)
      linarith
    obtain ⟨hn,_,hx,hy⟩ := unitary_least_slot ((mul_pos (hu i) hsk).trans_le hl)
      (h k hk).1 hsk (h k hk).2 (ha i) (hb i)
    exact ⟨hn,hx,hl,(mul_le_mul_of_nonneg_right (min_le_right _ _) hsk.le).trans hy⟩
  have aux (f : ℕ → ι → ℝ) (hf : ∀ k < m, ∀ i, u i * (s*r^k) ≤ f k i) :
      (∑ k ∈ range m, ∑ i, (f k i)⁻¹) ≤ A * (1-r⁻¹)⁻¹ / s := by
    calc
      _ ≤ ∑ k ∈ range m, A * (1 / (s*r^k)) := by
        refine sum_le_sum fun k hk => ?_
        dsimp only [A]
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [one_div, ← mul_inv]
        have := hu i
        have := zero_lt_one.trans hr
        exact one_div_le_one_div_of_le (by positivity) (hf k (mem_range.mp hk) i) |>
          fun h' => by simpa only [one_div] using h'
      _ ≤ _ := by
        rw [← mul_sum]
        apply (mul_le_mul_of_nonneg_left (unitary_round_reciprocal_bound hr hs m) hA).trans_eq
        ring
  exact ⟨fun k hk i => ⟨(he k hk i).1,(he k hk i).2.1⟩,
    aux (fun k i => unitaryMass (W k i)) (fun k hk i => (he k hk i).2.2.1),
    aux (fun k i => unitaryLeast (W k i)) (fun k hk i => (he k hk i).2.2.2)⟩

theorem unitary_disjoint_control (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    (l h : ι → ℝ) (hl : ∀ i, 9/10 ≤ l i) (hh : ∀ i, l i < h i)
    (hu : ∀ i, h i ≤ 1) {r : ℝ} (hr : 1 < r) :
    ∃ a b : ι → ℝ, (∀ i, l i < a i ∧ a i < b i ∧ b i < h i) ∧
      UnitarySlotControl E F a b r ∧
      ∀ (L s : ℝ), 0 < L → 0 < s → ∀ (i j : ι) (k m : ℕ), (i,k) ≠ (j,m) →
        Disjoint (unitarySlot (unitarySplit E \ (F : Set ℕ)) L (a i) (b i) (s*r^k))
          (unitarySlot (unitarySplit E \ (F : Set ℕ)) L (a j) (b j) (s*r^m)) := by
  obtain ⟨a,b,hab,hd⟩ := unitary_labeled_slots hr l h
    (fun i => lt_of_lt_of_le (by norm_num) (hl i)) hh
  exact ⟨a,b,hab,unitary_slot_reciprocals ht E F a b
    (fun i => (hl i).trans (hab i).1.le) (fun i => (hab i).2.1)
    (fun i => (hab i).2.2.trans_le (hu i)) hr, hd _⟩

end Manin
