import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! §3, Lemma 3.3, Step 1 over ℚ. Count the positive integers in any
residue class by complete blocks of length q and a final partial block. -/

namespace Manin

theorem progression_card_bounds {q a : ℕ} (hq : 1 ≤ q) (ha : a < q) (N : ℕ) :
    N / q ≤ ((Finset.Icc 1 N).filter fun n => n % q = a).card ∧
      ((Finset.Icc 1 N).filter fun n => n % q = a).card ≤ N / q + 1 := by
  obtain ⟨r, hr, hrq, he⟩ : ∃ r : ℕ, 1 ≤ r ∧ r ≤ q ∧ r % q = a := by
    by_cases h : a = 0
    · exact ⟨q, hq, le_rfl, (Nat.mod_self q).trans h.symm⟩
    · exact ⟨a, Nat.one_le_iff_ne_zero.mpr h, ha.le, Nat.mod_eq_of_lt ha⟩
  constructor
  · rw [← Finset.card_range (N / q)]
    refine Finset.card_le_card_of_injOn (fun k => q * k + r) ?_ ?_
    · intro k hk
      have hk' : k + 1 ≤ N / q := Finset.mem_range.mp hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hr.trans (Nat.le_add_left _ _), ?_⟩, ?_⟩
      · calc
          q * k + r ≤ q * (k + 1) := by rw [Nat.mul_succ]; exact Nat.add_le_add_left hrq _
          _ ≤ q * (N / q) := Nat.mul_le_mul_left q hk'
          _ ≤ N := Nat.mul_div_le _ _
      · rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, he]
    · intro k _ l _ h
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
  · rw [← Finset.card_range (N / q + 1)]
    refine Finset.card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
    · intro n hn m hm h
      change n / q = m / q at h
      calc
        n = n % q + q * (n / q) := (Nat.mod_add_div _ _).symm
        _ = m % q + q * (m / q) := by
          rw [(Finset.mem_filter.mp hn).2, (Finset.mem_filter.mp hm).2, h]
        _ = m := Nat.mod_add_div _ _

theorem progression_card_error {q a : ℕ} {X : ℝ} (hq : 1 ≤ q) (ha : a < q) (hX : 1 ≤ X) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter fun n => n % q = a).card : ℝ) - X / q| ≤ 1 := by
  obtain ⟨hl, hu⟩ := progression_card_bounds hq ha ⌊X⌋₊
  rw [← Nat.floor_div_natCast] at hl hu
  have h1 := Nat.cast_le (α := ℝ) |>.mpr hl
  have h2 := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_add, Nat.cast_one] at h2
  have h3 := Nat.floor_le (show 0 ≤ X / q from div_nonneg (zero_le_one.trans hX) (Nat.cast_nonneg q))
  have h4 := Nat.lt_floor_add_one (X / q)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def coprimeWindow (q : ℕ) (X : ℝ) : Finset {n : ℕ // 1 ≤ n ∧ n.Coprime q} :=
  (Finset.Icc 1 ⌊X⌋₊).subtype (fun n => 1 ≤ n ∧ n.Coprime q)

noncomputable def coprimeClass (q : ℕ) (n : {n : ℕ // 1 ≤ n ∧ n.Coprime q}) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime n.1 n.2.2

theorem mem_coprimeWindow (q : ℕ) (X : ℝ) (n : {n : ℕ // 1 ≤ n ∧ n.Coprime q}) :
    n ∈ coprimeWindow q X ↔ (n.1 : ℝ) ≤ X := by
  rw [coprimeWindow, Finset.mem_subtype, Finset.mem_Icc,
    and_iff_right n.2.1, Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.mp n.2.1)]

variable {q : ℕ} [NeZero q]

theorem card_coprimeClass (h : (ZMod q)ˣ) (X : ℝ) :
    ((coprimeWindow q X).filter fun n => coprimeClass q n = h).card =
      ((Finset.Icc 1 ⌊X⌋₊).filter fun n => n % q = (h : ZMod q).val).card := by
  refine Finset.card_bij (fun n _ => n.val) ?_ (fun _ _ _ _ hn => Subtype.ext hn) ?_
  · intro n hn
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hn, ?_⟩
    change n.val % q = (h : ZMod q).val
    rw [← ZMod.val_natCast, ← he, coprimeClass, ZMod.coe_unitOfCoprime]
  · intro n hn
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
    have hn' : (n : ZMod q) = (h : ZMod q) :=
      ZMod.val_injective q ((ZMod.val_natCast q n).trans he)
    have hcop : n.Coprime q := (ZMod.isUnit_iff_coprime n q).mp (hn'.symm ▸ h.isUnit)
    refine ⟨⟨n, (Finset.mem_Icc.mp hn).1, hcop⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_subtype.mpr hn, Units.ext ?_⟩, rfl⟩
    exact hn'

theorem coprimeClass_card_error (h : (ZMod q)ˣ) {X : ℝ} (hX : 1 ≤ X) :
    |(((coprimeWindow q X).filter fun n => coprimeClass q n = h).card : ℝ) - X / q| ≤ 1 := by
  rw [card_coprimeClass]
  exact progression_card_error (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) (ZMod.val_lt _) hX

open Filter Topology

theorem tendsto_coprimeClass_count (h : (ZMod q)ˣ) :
    Tendsto (fun X : ℝ => (((coprimeWindow q X).filter fun n => coprimeClass q n = h).card : ℝ) / X)
      atTop (𝓝 (1 / (q : ℝ))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (1 / ε)] with X hX hεX
  have hx : 0 < X := zero_lt_one.trans_le hX
  have he : 1 / X < ε := (div_lt_iff₀ hx).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hεX)
  rw [Real.dist_eq, ← mul_div_cancel_right₀ (1 / (q : ℝ)) hx.ne', ← sub_div, one_div,
    inv_mul_eq_div, abs_div, abs_of_pos hx]
  exact (div_le_div_of_nonneg_right (coprimeClass_card_error h hX) hx.le).trans_lt he

end Manin
