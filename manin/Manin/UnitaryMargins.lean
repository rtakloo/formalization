import Manin.UnitaryRounds
import Manin.UnitarySlots
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! §33. Stability of admissible scales under at most two divisions
per slot. Each fixed nonzero slope is indexed once in the finite family. -/

namespace Manin
open Real Filter Finset
open scoped Classical

variable {J κ : Type} [Fintype J]

def UnitaryMargins (ℓ : κ → (J → ℝ) →L[ℝ] ℝ) (ζ B : ℝ) (X : J → ℝ) : Prop :=
  (∀ j, B ^ ζ ≤ X j ∧ X j ≤ B ^ (1 / ζ)) ∧
  ∀ t, ζ * log B ≤ ℓ t (fun j => log (X j))

variable [Fintype κ]

theorem unitary_margin_loss (ℓ : κ → (J → ℝ) →L[ℝ] ℝ) {ζ : ℝ} (hz : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (B : ℝ) (X D : J → ℝ), 1 < B → UnitaryMargins ℓ ζ B X →
      (∀ j, 1 ≤ D j ∧ log (D j) ≤ η * log B) →
      UnitaryMargins ℓ (ζ / 2) B (fun j => X j / D j) := by
  let C := 1 + ∑ t, ‖ℓ t‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  have hc := zero_lt_one.trans_le hC
  let η := (ζ / 2) / C
  have hη : 0 < η := div_pos (half_pos hz) hc
  have hη' : C * η = ζ / 2 := mul_div_cancel₀ _ hc.ne'
  have hη'' : η ≤ ζ / 2 := hη' ▸ le_mul_of_one_le_left hη.le hC
  refine ⟨η, hη, ?_⟩
  intro B X D hB hx hd
  have hb := zero_lt_one.trans hB
  have hl := log_pos hB
  have hp (j : J) := (rpow_pos_of_pos hb ζ).trans_le (hx.1 j).1
  have hD (j : J) := zero_lt_one.trans_le (hd j).1
  constructor
  · intro j
    refine ⟨(rpow_le_iff_le_log hb (div_pos (hp j) (hD j))).mpr ?_, ?_⟩
    · rw [log_div (hp j).ne' (hD j).ne']
      have hlo := (rpow_le_iff_le_log hb (hp j)).mp (hx.1 j).1
      linarith only [hlo, (hd j).2, mul_le_mul_of_nonneg_right hη'' hl.le]
    · refine (div_le_self (hp j).le (hd j).1).trans ((hx.1 j).2.trans ?_)
      exact rpow_le_rpow_of_exponent_le hB.le
        (one_div_le_one_div_of_le (half_pos hz) (half_le_self hz.le))
  · intro t
    have hn : ‖fun j => log (D j)‖ ≤ η * log B := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hη.le hl.le)).mpr
      intro j
      rw [Real.norm_of_nonneg (log_nonneg (hd j).1)]
      exact (hd j).2
    have ht : ‖ℓ t‖ ≤ C := by
      exact (single_le_sum (f := fun i => ‖ℓ i‖) (fun _ _ => norm_nonneg _)
        (mem_univ t)).trans (le_add_of_nonneg_left zero_le_one)
    have he : ℓ t (fun j => log (D j)) ≤ ζ / 2 * log B := by
      refine (le_abs_self _).trans ((ℓ t).le_opNorm _ |>.trans ?_)
      rw [← hη', mul_assoc]
      exact mul_le_mul ht hn (norm_nonneg _) hc.le
    have heq : (fun j => log (X j / D j)) =
        (fun j => log (X j)) - (fun j => log (D j)) :=
      funext fun j => log_div (hp j).ne' (hD j).ne'
    rw [heq, map_sub]
    linarith only [hx.2 t, he]

/-- A padding value of one records a missing division. The label map
allows multiple slot types to affect the same scale. -/
noncomputable def unitarySlotDivisor {ι : Type} [Fintype ι] (m : ℕ) (label : ι → J)
    (p : ℕ → ι → Fin 2 → ℕ) (j : J) : ℝ :=
  ∏ k ∈ range m, ∏ i, ∏ d, if label i = j then (p k i d : ℝ) else 1

theorem unitary_slot_margins (ι : Type) [Fintype ι] (ℓ : κ → (J → ℝ) →L[ℝ] ℝ)
    {ζ r : ℝ} (hz : 0 < ζ) (hr : 1 < r) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (B : ℝ) (X : J → ℝ) (P : Set ℕ)
      (a b : ι → ℝ) (label : ι → J) (p : ℕ → ι → Fin 2 → ℕ),
      1 < B → UnitaryMargins ℓ ζ B X → (∀ i, 0.9 ≤ a i) →
      (∀ k < m, ∀ i d, p k i d = 1 ∨
        p k i d ∈ unitarySlot P (log B) (a i) (b i) (s * r ^ k)) →
      UnitaryMargins ℓ (ζ / 2) B (fun j => X j / unitarySlotDivisor m label p j) := by
  obtain ⟨η, heta, hη⟩ := unitary_margin_loss ℓ hz
  filter_upwards [unitary_round_log_loss_small ι hr heta, eventually_ge_atTop (0 : ℝ)]
    with s hs hs'
  intro m B X P a b label p hB hx ha hp
  apply hη B X _ hB hx
  intro j
  let u (k : ℕ) (i : ι) (d : Fin 2) := if label i = j then p k i d else 1
  have hL := log_pos hB
  have hr' := zero_lt_one.trans hr
  have hbound (k : ℕ) (hk : k < m) (i : ι) (d : Fin 2) :
      1 ≤ (u k i d : ℝ) ∧ log (u k i d : ℝ) ≤ log B * exp (-0.9 * s * r ^ k) := by
    by_cases h : u k i d = 1
    · rw [h, Nat.cast_one, log_one]
      exact ⟨le_rfl, (mul_pos hL (exp_pos _)).le⟩
    have hlabel : label i = j := Classical.byContradiction fun h' => h (if_neg h')
    have he : u k i d = p k i d := if_pos hlabel
    have hslot := (hp k hk i d).resolve_left (he ▸ h)
    obtain ⟨_, hlo, hhi⟩ := unitary_slot_bounds hslot
    have hlog := (mul_pos hL (exp_pos _)).trans_le hlo
    have hn : p k i d ≠ 0 := by
      intro h0
      simp [h0] at hlog
    rw [he]
    refine ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn, hhi.le.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hL.le
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (ha i)
      (show 0 ≤ s * r ^ k by positivity)]
  have heq : exp (∑ k ∈ range m, ∑ i, ∑ d, log (u k i d : ℝ)) =
      unitarySlotDivisor m label p j := by
    rw [exp_sum, unitarySlotDivisor]
    refine prod_congr rfl fun k hk => ?_
    rw [exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [exp_sum]
    refine prod_congr rfl fun d _ => ?_
    rw [exp_log (zero_lt_one.trans_le (hbound k (mem_range.mp hk) i d).1)]
    simp [u]
  rw [← heq, log_exp]
  refine ⟨one_le_exp_iff.mpr ?_, (hs m _ hL u fun k hk i d => (hbound k hk i d).2).le⟩
  exact sum_nonneg fun k hk => sum_nonneg fun i _ => sum_nonneg fun d _ =>
    log_nonneg (hbound k (mem_range.mp hk) i d).1

end Manin
