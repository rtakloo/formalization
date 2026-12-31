import Manin.UnitarySlotMass
import Manin.UnitaryBlocks
import Manin.UnitaryRounds

/-! §33. A single choice for all labels, factors and rounds. -/
namespace Manin
open NumberField Real Filter Topology
open scoped Classical

theorem unitary_marked_windows (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    {ι : Type} [Fintype ι] (l h : ι → ℝ)
    (hl : ∀ i, 9/10 ≤ l i) (hh : ∀ i, l i < h i) (hu : ∀ i, h i ≤ 1)
    {r : ℝ} (hr : 1 < r) :
    let P := unitarySplit E \ (F : Set ℕ)
    let δ := (Module.finrank ℚ E : ℝ)⁻¹
    ∃ a b : ι → ℝ, (∀ i, l i < a i ∧ a i < b i ∧ b i < h i) ∧
      (∀ L s₀ : ℝ, 0 < L → 0 < s₀ →
        ∀ (i j : ι) (k m : ℕ), (i,k) ≠ (j,m) →
          Disjoint (unitarySlot P L (a i) (b i) (s₀*r^k))
            (unitarySlot P L (a j) (b j) (s₀*r^m))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ s₀ : ℝ in atTop, ∀ i : ι, ∀ k : ℕ,
        ∀ L β : ℝ, 1 ≤ L → 0 < β → s₀*r^k ≤ (1-β)*log L →
        let s := s₀*r^k
        let W := unitarySlot P L (a i) (b i) s
        |unitaryMass W - δ * (b i-a i) * s| < ε ∧
        W.Nonempty ∧ ∀ p ∈ W, p ∈ P ∧ L ^ β ≤ log p ∧ log p < L * exp (-(9/10*s)) := by
  dsimp only
  obtain ⟨a,b,hab,hd⟩ := unitary_labeled_slots hr l h
    (fun i => lt_of_lt_of_le (by norm_num) (hl i)) hh
  refine ⟨a,b,hab,hd _ ,fun ε he => ?_⟩
  have hb (i : ι) := (hab i).2.2.trans_le (hu i)
  have hm := unitary_slot_uniform (unitary_exclude_estimate (unitary_split_estimate ht E) F)
    a b (fun i => (hab i).2.1) hb he
  have hx := Filter.eventually_all.mpr fun i =>
    (unitary_split_slot_size ht E F (hab i).2.1 (hb i)).2
  obtain ⟨M,hM⟩ := eventually_atTop.1 hx
  filter_upwards [hm, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop M] with s₀ hs hp hM'
  intro i k L β hL hβ hf
  have hsk : s₀ ≤ s₀*r^k := le_mul_of_one_le_right hp.le (one_le_pow₀ hr.le)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hlog : exp (s₀*r^k) ≤ L :=
    (exp_le_exp.mpr (hf.trans (by nlinarith [log_nonneg hL]))).trans_eq (exp_log hL')
  refine ⟨hs i _ _ hsk hlog, ?_, fun p h => ⟨(unitary_slot_bounds h).1,
    unitary_slot_scale h hL' (hp.le.trans hsk) hf ((hl i).trans (hab i).1.le) (hb i).le⟩⟩
  have hm' := (hM _ (hM'.trans hsk) i L hlog).1
  have hpos := lt_of_lt_of_le (div_pos (mul_pos (mul_pos
    (inv_pos.mpr (Nat.cast_pos.mpr (show 0 < Module.finrank ℚ E from Module.finrank_pos)))
    (sub_pos.mpr (hab i).2.1)) (hp.trans_le hsk)) zero_lt_two) hm'
  by_contra hem
  rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hpos
  simp [unitaryMass] at hpos

theorem unitary_depth_floor {β : ℝ} (hb : 0 < β) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℝ, s ≤ (1-β)*log L → log L ≤ 2*(L*exp (-s)) := by
  filter_upwards [(isLittleO_log_rpow_atTop hb).bound zero_lt_one,
    eventually_gt_atTop (1 : ℝ)] with L hl hL
  intro s hs
  have hp := zero_lt_one.trans hL
  rw [one_mul, Real.norm_of_nonneg (log_pos hL).le,
    Real.norm_of_nonneg (rpow_nonneg hp.le _)] at hl
  have he : L ^ β ≤ L * exp (-s) := by
    rw [rpow_def_of_pos hp, ← exp_log hp, log_exp, ← exp_add, exp_le_exp]
    linarith
  linarith [log_pos hL]

theorem unitary_slot_loss {ι : Type} [Fintype ι] {r ε : ℝ} (hr : 1 < r) (he : 0 < ε)
    (P : Set ℕ) (a b : ι → ℝ) (ha : ∀ i, 9/10 ≤ a i) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (L : ℝ), 0 < L →
      ∀ p : ℕ → ι → Fin 2 → ℕ,
        (∀ k < m, ∀ i d, p k i d ∈ unitarySlot P L (a i) (b i) (s*r^k)) →
        (∑ k ∈ Finset.range m, ∑ i, ∑ d, log (p k i d : ℝ)) < ε * L := by
  filter_upwards [unitary_round_log_loss_small ι hr he, eventually_ge_atTop (0 : ℝ)]
    with s hs h0
  intro m L hL p hp
  refine hs m L hL p fun k hk i d => ?_
  apply le_trans (unitary_slot_bounds (hp k hk i d)).2.2.le
  apply mul_le_mul_of_nonneg_left _ hL.le
  have hr' := zero_lt_one.trans hr
  apply exp_le_exp.mpr
  convert neg_le_neg (mul_le_mul_of_nonneg_right (ha i)
    (show 0 ≤ s*r^k by positivity)) using 1
  ring

/-- Transfer the same scale comparisons to the lower endpoint of any
retained block, even when the endpoint itself is not prime. -/
theorem unitary_slot_base {P : Set ℕ} {L a b s : ℝ} {p : ℕ}
    (hp : p ∈ unitarySlot P L a b s) :
    ∃ n : ℕ, 2 ^ n ∈ unitarySlot Set.univ L a b s ∧
      p ∈ unitaryWindow P ((2 : ℝ)^n) ((2 : ℝ)^(n+1)) ∧
      unitaryWindow P ((2 : ℝ)^n) ((2 : ℝ)^(n+1)) ⊆ unitarySlot P L a b s := by
  obtain ⟨n,hl,hu,hm⟩ := (unitary_mem_dyadic (exp_pos _)).mp hp
  refine ⟨n,(unitary_mem_dyadic (exp_pos _)).mpr ⟨n,hl,hu,?_⟩,hm,
    fun _ h => (unitary_mem_dyadic (exp_pos _)).mpr ⟨n,hl,hu,h⟩⟩
  apply unitary_mem_window.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),Set.mem_univ _,?_⟩
  push_cast
  exact ⟨le_rfl,pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)⟩

end Manin
