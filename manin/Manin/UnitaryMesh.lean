import Manin.UnitaryFixed
import Manin.UnitaryContactWeight

/-! §34. Eligible primes in fixed relative cells of the dyadic blocks.
All constants are chosen before the block and the prime restrictions.
These estimates concern the prime marginal only. The geometric coset
law and comparison of frame averages remain separate inputs. -/

namespace Manin

open Filter Topology Real
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {F : Finset ℕ} {N : ℕ} {block : ι → ℕ}

def UnitaryMeshBlock (w : UnitaryFixed E F N block) (L s : ℝ) (i : ι) (Q : ℝ) : Prop :=
  (∃ n : ℕ, Q = (2 : ℝ) ^ n) ∧
    exp (L * exp (-(w.b i * s))) ≤ Q ∧ 2 * Q ≤ exp (L * exp (-(w.a i * s)))

theorem UnitaryMeshBlock.fullScale {w : UnitaryFixed E F N block} {L s Q : ℝ} {i : ι}
    (hq : UnitaryMeshBlock w L s i Q) : UnitaryFullScale N (block i) L s Q := by
  obtain ⟨⟨n, hn⟩, hlo, hhi⟩ := hq
  obtain ⟨ha, hab, hb⟩ := w.bounds i
  exact ⟨n, w.a i, w.b i, hn, ha, hab, hb, hlo, hhi⟩

theorem unitary_mesh_block {w : UnitaryFixed E F N block} {L s : ℝ} {i : ι} {p : ℕ}
    (hp : p ∈ unitaryFixedSlot w L s i) :
    ∃ Q : ℝ, UnitaryMeshBlock w L s i Q ∧
      p ∈ unitaryWindow (unitarySplit E \ (F : Set ℕ)) Q (2 * Q) := by
  obtain ⟨n, hl, hu, h⟩ := (unitary_mem_dyadic (exp_pos _)).mp hp
  rw [pow_succ'] at hu h
  exact ⟨_, ⟨⟨n, rfl⟩, hl, hu⟩, h⟩

theorem unitary_mesh_subset {w : UnitaryFixed E F N block} {L s Q : ℝ} {i : ι}
    (hq : UnitaryMeshBlock w L s i Q) {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 2) :
    unitaryWindow (unitarySplit E \ (F : Set ℕ)) (a * Q) (b * Q) ⊆ unitaryFixedSlot w L s i := by
  obtain ⟨⟨n, rfl⟩, hl, hu⟩ := hq
  intro p hp
  obtain ⟨hn, he, h₁, h₂⟩ := unitary_mem_window.mp hp
  rw [← pow_succ'] at hu
  exact (unitary_mem_dyadic (exp_pos _)).mpr ⟨n, hl, hu, unitary_mem_window.mpr
    ⟨hn, he, (le_mul_of_one_le_left (by positivity) ha).trans h₁,
      h₂.trans_le (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hb (by positivity))⟩⟩

theorem unitary_mesh_lower {w : UnitaryFixed E F N block} {L s Q : ℝ} {i : ι}
    (hL : 0 < L) (hs : 0 ≤ s) (hf : s ≤ (1 - unitaryScaleBeta N) * log L)
    (hq : UnitaryMeshBlock w L s i Q) : exp (L ^ unitaryScaleBeta N) ≤ Q := by
  have hg := unitary_gamma_pos N
  have hb : w.b i ≤ 1 := (w.bounds i).2.2.trans
    (sub_le_self _ (by unfold unitaryBlockStart; positivity))
  refine le_trans (exp_le_exp.mpr ?_) hq.2.1
  rw [Real.rpow_def_of_pos hL, ← exp_log hL, log_exp, ← exp_add, exp_le_exp]
  linarith only [hf, mul_le_mul_of_nonneg_right hb hs]

theorem unitary_mesh_cap {W : Finset ℕ} {c Q : ℝ} (hc : 0 < c) (hq : 1 < Q)
    (hw : UnitaryContactBounds W c Q) (p : ℕ) :
    unitaryContactWeight W p ≤ (2 / c) * (log Q / Q) := by
  have h₀ := zero_lt_one.trans hq
  have hl := log_pos hq
  calc
    _ ≤ 2 / (W.card : ℝ) := (hw.2.2.2.2.2 p).2
    _ ≤ 2 / (c * (Q / log Q)) := div_le_div_of_nonneg_left zero_le_two (by positivity) hw.2.1.le
    _ = _ := by field_simp

theorem unitary_mesh_contact (ht : UnitaryChebotarev) (w : UnitaryFixed E F N block)
    {κ : Type} [Fintype κ] (a b : κ → ℝ) (ha : ∀ j, 1 ≤ a j)
    (hab : ∀ j, a j < b j) (hb : ∀ j, b j ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ s : ℝ, 0 ≤ s →
      s ≤ (1 - unitaryScaleBeta N) * log L → ∀ (i : ι) (Q : ℝ),
      UnitaryMeshBlock w L s i Q → ∀ j : κ,
      let W := unitaryWindow (unitarySplit E \ (F : Set ℕ)) (a j * Q) (b j * Q)
      W ⊆ unitaryFixedSlot w L s i ∧ UnitaryContactBounds W c Q ∧
      (∀ p : ℕ, unitaryContactWeight W p ≤ (2 / c) * (log Q / Q)) ∧
      ∀ U : Finset ℕ, U ⊆ W →
        (∑ p ∈ U, unitaryContactWeight W p) ≤ 1 ∧
        ∀ f : ℕ → ℝ, (∀ p ∈ W, 0 ≤ f p) →
          (∑ p ∈ U, unitaryContactWeight W p * f p) ≤
            2 / (W.card : ℝ) * ∑ p ∈ W, f p := by
  obtain ⟨c, hc, h⟩ := unitary_split_contact ht E F a b ha hab hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (1 : ℝ)))
  have hx := tendsto_exp_atTop.comp (tendsto_rpow_atTop (unitary_beta_range N).1)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hx.eventually (eventually_ge_atTop T), eventually_gt_atTop (0 : ℝ)]
    with L hl hL
  intro s hs hf i Q hq j W
  obtain ⟨hw, hQ⟩ := hT Q (hl.trans (unitary_mesh_lower hL hs hf hq))
  have h₀ := zero_lt_one.trans hQ
  have hW : UnitaryContactBounds W c Q := hw j
  have hn : W.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    ((mul_pos hc (div_pos h₀ (log_pos hQ))).trans hW.2.1))
  exact ⟨unitary_mesh_subset hq (ha j) (hb j), hW, unitary_mesh_cap hc hQ hW,
    fun _ hu => unitary_contact_restrict h₀ hn hW.1 hu⟩

end Manin
