import Manin.UnitarySlotMass

/-! §32. The eligible primes and their reciprocal weights before (LC).
The shape family is fixed before the common threshold is chosen. Later
restrictions retain the weights of the full eligible set. -/

namespace Manin

open Filter Topology Real
open scoped Classical

noncomputable def unitaryContactWeight (W : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ W then (p : ℝ)⁻¹ / unitaryMass W else 0

theorem unitary_contact_weights {Q : ℝ} {W : Finset ℕ} (hQ : 0 < Q) (hn : W.Nonempty)
    (hw : ∀ p ∈ W, Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) :
    0 < unitaryMass W ∧ (∑ p ∈ W, unitaryContactWeight W p) = 1 ∧
      ∀ p : ℕ, 0 ≤ unitaryContactWeight W p ∧
        unitaryContactWeight W p ≤ 2 / (W.card : ℝ) := by
  have hm : 0 < unitaryMass W :=
    Finset.sum_pos (fun p hp => inv_pos.mpr (hQ.trans_le (hw p hp).1)) hn
  refine ⟨hm, ?_, fun p => ?_⟩
  · calc
      _ = ∑ p ∈ W, (p : ℝ)⁻¹ / unitaryMass W :=
        Finset.sum_congr rfl fun p hp => if_pos hp
      _ = 1 := by rw [← Finset.sum_div]; exact div_self hm.ne'
  · by_cases hp : p ∈ W
    · rw [unitaryContactWeight, if_pos hp]
      exact ⟨by positivity, unitary_twice_uniform hQ hw hp⟩
    · rw [unitaryContactWeight, if_neg hp]
      exact ⟨le_rfl, by positivity⟩

/-- The sum on an arbitrary restriction can decrease to zero.
The denominator in both bounds is still attached to W. -/
theorem unitary_contact_restrict {Q : ℝ} {W U : Finset ℕ} (hQ : 0 < Q) (hn : W.Nonempty)
    (hw : ∀ p ∈ W, Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) (hu : U ⊆ W) :
    (∑ p ∈ U, unitaryContactWeight W p) ≤ 1 ∧
    ∀ f : ℕ → ℝ, (∀ p ∈ W, 0 ≤ f p) →
      (∑ p ∈ U, unitaryContactWeight W p * f p) ≤
        2 / (W.card : ℝ) * ∑ p ∈ W, f p := by
  obtain ⟨_, ht, hb⟩ := unitary_contact_weights hQ hn hw
  constructor
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hu (fun p _ _ => (hb p).1)).trans_eq ht
  · intro f hf
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ W, unitaryContactWeight W p * f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hu (fun p hp _ => mul_nonneg (hb p).1 (hf p hp))
      _ ≤ _ := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hb p).2 (hf p hp)

/-- The stronger count and its consequence at L = log B, with the same
positive constant for each fixed shape of the mesh. -/
def UnitaryContactBounds (W : Finset ℕ) (c Q : ℝ) : Prop :=
  (∀ p ∈ W, Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) ∧
  c * (Q / log Q) < (W.card : ℝ) ∧
  (∀ L : ℝ, 1 ≤ L → c * L ^ (-(1 : ℝ) / 4) * (Q / log Q) < (W.card : ℝ)) ∧
  0 < unitaryMass W ∧ (∑ p ∈ W, unitaryContactWeight W p) = 1 ∧
  ∀ p : ℕ, 0 ≤ unitaryContactWeight W p ∧ unitaryContactWeight W p ≤ 2 / (W.card : ℝ)

theorem unitary_split_contact (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    {ι : Type} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i < b i)
    (hb : ∀ i, b i ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℝ in atTop, ∀ i : ι, UnitaryContactBounds
      (unitaryWindow (unitarySplit E \ (F : Set ℕ)) (a i * Q) (b i * Q)) c Q := by
  let P := unitarySplit E \ (F : Set ℕ)
  let δ := (Module.finrank ℚ E : ℝ)⁻¹
  have hd : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  have hc : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c < δ * (b i - a i) / 2 := by
    apply eventually_all.mpr
    intro i
    have hp := half_pos (mul_pos hd (sub_pos.mpr (hab i)))
    filter_upwards [Ioo_mem_nhdsGT hp] with c h using h.2
  obtain ⟨c, hc₀, hc'⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).and hc).exists
  change 0 < c at hc₀
  refine ⟨c, hc₀, ?_⟩
  have hP : UnitaryPrimeEstimate P δ := unitary_exclude_estimate (unitary_split_estimate ht E) F
  have h := eventually_all.mpr fun i => unitary_interval_lower hP hd
    (zero_lt_one.trans_le (ha i)) (hab i)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with Q hQ h₁
  intro i
  let W := unitaryWindow P (a i * Q) (b i * Q)
  have h₀ := zero_lt_one.trans h₁
  have hpos := div_pos h₀ (log_pos h₁)
  have hcard : c * (Q / log Q) < (W.card : ℝ) :=
    (mul_lt_mul_of_pos_right (hc' i) hpos).trans (hQ i)
  have hn : W.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hc₀ hpos).trans hcard))
  have hw (p : ℕ) (hp : p ∈ W) : Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q := by
    obtain ⟨_, _, hl, hu⟩ := unitary_mem_window.mp hp
    exact ⟨(le_mul_of_one_le_left h₀.le (ha i)).trans hl,
      hu.trans_le (mul_le_mul_of_nonneg_right (hb i) h₀.le)⟩
  refine ⟨hw, hcard, ?_, unitary_contact_weights h₀ hn hw⟩
  intro L hL
  have hpow : L ^ (-(1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hc₀.le hpow) hpos.le) hcard

theorem unitary_full_contact (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℝ in atTop, UnitaryContactBounds
      (unitaryWindow (unitarySplit E \ (F : Set ℕ)) Q (2 * Q)) c Q := by
  obtain ⟨c, hc, h⟩ := unitary_split_contact ht E F (fun _ : Unit => 1) (fun _ => 2)
    (fun _ => le_rfl) (fun _ => one_lt_two) (fun _ => le_rfl)
  exact ⟨c, hc, h.mono fun Q hQ => by simpa only [one_mul] using hQ ()⟩

end Manin
