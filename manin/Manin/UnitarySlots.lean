import Manin.UnitaryDyadic
import Manin.UnitaryCenters

/-! §33. In the coordinate a = 1 - u the log endpoints are
L exp(-b s), L exp(-a s), where L = log B and a < b. -/
namespace Manin
open Real Filter Topology
open scoped Classical

noncomputable def unitarySlot (P : Set ℕ) (L a b s : ℝ) :=
  unitaryDyadic P (exp (L * exp (-(b*s)))) (exp (L * exp (-(a*s))))

theorem unitary_slot_bounds {P : Set ℕ} {L a b s : ℝ} {p : ℕ}
    (hp : p ∈ unitarySlot P L a b s) :
    p ∈ P ∧ L * exp (-(b*s)) ≤ log p ∧ log p < L * exp (-(a*s)) := by
  obtain ⟨i,hl,hu,hm⟩ := (unitary_mem_dyadic (exp_pos _)).mp hp
  obtain ⟨hn,hP,h₁,h₂⟩ := unitary_mem_window.mp hm
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hn
  exact ⟨hP, (Real.le_log_iff_exp_le hpos).mpr (hl.trans h₁),
    (Real.log_lt_iff_lt_exp hpos).mpr (h₂.trans_le hu)⟩

theorem unitary_slot_scale {P : Set ℕ} {L a b s β : ℝ} {p : ℕ}
    (hp : p ∈ unitarySlot P L a b s) (hL : 0 < L) (hs : 0 ≤ s)
    (hf : s ≤ (1-β) * log L) (ha : 9/10 ≤ a) (hb : b ≤ 1) :
    L ^ β ≤ log p ∧ log p < L * exp (-(9/10*s)) := by
  obtain ⟨_,h₁,h₂⟩ := unitary_slot_bounds hp
  refine ⟨le_trans ?_ h₁, h₂.trans_le (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha hs))) hL.le)⟩
  rw [Real.rpow_def_of_pos hL, ← exp_log hL, log_exp, ← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hb hs]

theorem unitary_slot_gap {P : Set ℕ} {L a b c d s g : ℝ} {p q : ℕ}
    (hp : p ∈ unitarySlot P L a b s) (hq : q ∈ unitarySlot P L c d s)
    (hL : 0 < L) (hs : 0 ≤ s) (hg : d + g ≤ a) :
    exp (g*s) * log p < log q := by
  have hu := (unitary_slot_bounds hp).2.2
  have hl := (unitary_slot_bounds hq).2.1
  refine (mul_lt_mul_of_pos_left hu (exp_pos (g*s))).trans_le (le_trans ?_ hl)
  rw [mul_left_comm, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hL.le

theorem unitary_slot_disjoint {P : Set ℕ} {L a b c d s t : ℝ} (hL : 0 < L)
    (h : Disjoint (Set.Icc (a*s) (b*s)) (Set.Icc (c*t) (d*t))) :
    Disjoint (unitarySlot P L a b s) (unitarySlot P L c d t) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have aux {a b s : ℝ} (hm : p ∈ unitarySlot P L a b s) :
      -log (log p / L) ∈ Set.Icc (a*s) (b*s) := by
    obtain ⟨_, h₁, h₂⟩ := unitary_slot_bounds hm
    have hpos : 0 < log p / L := div_pos ((mul_pos hL (exp_pos _)).trans_le h₁) hL
    have hlo := (Real.le_log_iff_exp_le hpos).mpr ((le_div_iff₀ hL).mpr
      ((mul_comm _ _).le.trans h₁))
    have hhi := (Real.log_lt_iff_lt_exp hpos).mpr ((div_lt_iff₀ hL).mpr
      (h₂.trans_eq (mul_comm _ _)))
    exact ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp h (aux hp) (aux hq)

theorem unitary_labeled_slots {ι : Type} [Fintype ι] {r : ℝ} (hr : 1 < r)
    (l h : ι → ℝ) (hl : ∀ i, 0 < l i) (hh : ∀ i, l i < h i) :
    ∃ a b : ι → ℝ, (∀ i, l i < a i ∧ a i < b i ∧ b i < h i) ∧
      ∀ (P : Set ℕ) (L s : ℝ), 0 < L → 0 < s →
      ∀ (i j : ι) (k m : ℕ), (i,k) ≠ (j,m) →
        Disjoint (unitarySlot P L (a i) (b i) (s*r^k))
          (unitarySlot P L (a j) (b j) (s*r^m)) := by
  obtain ⟨a,b,hab,hd⟩ := unitary_centers hr l h hl hh
  refine ⟨a,b,hab,fun P L s hL hs i j k m hne => unitary_slot_disjoint hL ?_⟩
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hm : x/s ∈ Set.Icc (a i * r^k) (b i * r^k) := by
     exact ⟨(le_div_iff₀ hs).mpr (by rw [mul_assoc, mul_comm _ s]; exact hx.1),
      (div_le_iff₀ hs).mpr (by rw [mul_assoc, mul_comm _ s]; exact hx.2)⟩
  apply Set.disjoint_left.mp (hd i j k m hne) hm
  · exact ⟨(le_div_iff₀ hs).mpr (by rw [mul_assoc, mul_comm _ s]; exact hy.1),
      (div_le_iff₀ hs).mpr (by rw [mul_assoc, mul_comm _ s]; exact hy.2)⟩

theorem unitary_slot_power {a b c d : ℝ} (hgap : d < a) (M : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ (P : Set ℕ) (L : ℝ), 0 < L →
      ∀ p ∈ unitarySlot P L a b s, ∀ q ∈ unitarySlot P L c d s,
        (p : ℝ) ^ M < q := by
  have ht : Tendsto (fun s : ℝ => exp ((a-d)*s)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hgap))
  filter_upwards [ht.eventually (eventually_ge_atTop M), eventually_ge_atTop (0 : ℝ)]
    with s hs h0
  intro P L hL p hp q hq
  have hp' := (mul_pos hL (exp_pos _)).trans_le (unitary_slot_bounds hp).2.1
  have hq' := (mul_pos hL (exp_pos _)).trans_le (unitary_slot_bounds hq).2.1
  have hpn : (0 : ℝ) < p := by
    by_contra! h
    simp [le_antisymm h (Nat.cast_nonneg p)] at hp'
  have hqn : (0 : ℝ) < q := by
    by_contra! h
    simp [le_antisymm h (Nat.cast_nonneg q)] at hq'
  rw [rpow_def_of_pos hpn, ← log_lt_log_iff (exp_pos _) hqn, log_exp, mul_comm]
  exact (mul_le_mul_of_nonneg_right hs hp'.le).trans_lt
    (unitary_slot_gap hp hq hL h0 (by linarith : d + (a-d) ≤ a))

theorem unitary_last_scale {γ a b : ℝ} (ha : 1 - 2*γ ≤ a) (hb : b ≤ 1 - γ)
    (hg : 0 < γ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (P : Set ℕ) (L : ℝ), 0 < L →
      ∀ p ∈ unitarySlot P L a b s,
        let D := L * exp (-s)
        D * exp (γ*s) ≤ log p ∧ log p < D * exp (2*γ*s) ∧ 2*D < ε * log p := by
  have ht : Tendsto (fun s : ℝ => exp (γ*s)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)
  filter_upwards [ht.eventually (eventually_gt_atTop (2/ε)), eventually_ge_atTop (0 : ℝ)]
    with s hs h0
  intro P L hL p hp
  obtain ⟨_,hl,hu⟩ := unitary_slot_bounds hp
  have h₁ : L * exp (-s) * exp (γ*s) ≤ log p := by
    rw [mul_assoc, ← exp_add]
    exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hL.le) hl
  refine ⟨h₁,hu.trans_le ?_,?_⟩
  · rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hL.le
  · have ht' := mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp hs) (mul_pos hL (exp_pos (-s)))
    nlinarith [mul_le_mul_of_nonneg_left h₁ he.le]

end Manin
