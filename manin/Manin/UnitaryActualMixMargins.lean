import Manin.UnitaryActualMixCover
import Manin.UnitaryMarkMesh
import Manin.UnitaryMargins

/-! §35, v1 lines 7932–7938, using §21 lines 5803–5816.
For the application, identify `ℓ` with the finite family of nonzero forms on
the left of (slopes) in §18. The bounds `a` and `M` on the normalized coordinates
and the lower bound `a` on the normalized slopes are inputs from the fixed compact
subset of the interior. The parent scale works for every relative mesh cell.
The frozen left endpoints also obey the same margin. -/

namespace Manin

open Real NumberField
open scoped nonZeroDivisors

variable {ι σ : Type} [Fintype ι] [Fintype σ]

private theorem mix_log_margin (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) {a M E : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hE : 0 ≤ E) :
    ∃ ζ T : ℝ, 0 < ζ ∧ ∀ (B : ℝ) (t X : ι → ℝ), 1 < B → T ≤ log B →
      (∀ i, a ≤ t i / log B ∧ t i / log B ≤ M) →
      (∀ s, a ≤ ℓ s t / log B) →
      (∀ i, 0 < X i ∧ |log (X i) - t i| ≤ E) → UnitaryMargins ℓ ζ B X := by
  let C := 1 + ∑ s, ‖ℓ s‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let ζ := min (a / 2) (1 / (M + 1))
  have hz : 0 < ζ := lt_min (half_pos ha) (one_div_pos.mpr (by linarith))
  have hzu : M + 1 ≤ 1 / ζ := by
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le hz (min_le_right (a / 2) (1 / (M + 1)))
  refine ⟨ζ, max E (C * E / (a / 2)), hz, ?_⟩
  intro B t X hB hT ht hs hx
  have hL := log_pos hB
  have he : E ≤ log B := (max_le_iff.mp hT).1
  have hc : C * E ≤ a / 2 * log B := by
    rw [mul_comm (a / 2)]
    exact (div_le_iff₀ (half_pos ha)).mp (max_le_iff.mp hT).2
  have hce : E ≤ C * E := le_mul_of_one_le_left hE hC
  have hl : ζ * log B ≤ a / 2 * log B :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
  rw [div_mul_eq_mul_div] at hl hc
  have hbound : ζ * log B + C * E ≤ a * log B :=
    (add_le_add hl hc).trans_eq (add_halves _)
  constructor
  · intro i
    obtain ⟨hp, hxi⟩ := hx i
    obtain ⟨hlo, hhi⟩ := abs_le.mp hxi
    refine ⟨(rpow_le_iff_le_log (zero_lt_one.trans hB) hp).mpr ?_, ?_⟩
    · have ht' := (le_div_iff₀ hL).mp (ht i).1
      linarith only [hbound, hce, hlo, ht']
    · rw [le_rpow_iff_log_le hp (zero_lt_one.trans hB)]
      linarith only [he, hhi, (div_le_iff₀ hL).mp (ht i).2,
        mul_le_mul_of_nonneg_right hzu hL.le]
  · intro s
    let y := fun i ↦ log (X i)
    have hn : ‖y - t‖ ≤ E := by
      apply (pi_norm_le_iff_of_nonneg hE).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact (hx i).2
    have hf : ‖ℓ s‖ ≤ C :=
      (Finset.single_le_sum (f := fun r ↦ ‖ℓ r‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ s)).trans (le_add_of_nonneg_left zero_le_one)
    have hd : |ℓ s (y - t)| ≤ C * E :=
      ((ℓ s).le_opNorm _).trans (mul_le_mul hf hn (norm_nonneg _) (zero_le_one.trans hC))
    rw [map_sub] at hd
    change ζ * log B ≤ ℓ s y
    have hs' := (le_div_iff₀ hL).mp (hs s)
    linarith only [hbound, (abs_le.mp hd).1, hs']

/-- Choose the margin and the threshold before the target and the mesh.
The offset bound is the first conclusion of unitary_actual_mix_cover. -/
theorem unitary_actual_mix_margins (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) (N : ℕ)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ ζ T : ℝ, 0 < ζ ∧ ∀ (B : ℝ) (t : ι → ℝ), 1 < B → T ≤ log B →
      (∀ i, a ≤ t i / log B ∧ t i / log B ≤ M) →
      (∀ s, a ≤ ℓ s t / log B) →
      (∀ d ∈ unitaryMixOffsets ι N, ∀ i,
        |log (unitaryMixScale t d i) - t i| ≤ ((N : ℝ) + 1) * log 2) →
      ∀ d ∈ unitaryMixOffsets ι N, UnitaryMargins ℓ ζ B (unitaryMixScale t d) ∧
        ∀ {κ : Type} [Fintype κ] {δ : ℝ} (mesh : UnitaryMarkMesh κ δ) (j : ι → κ),
          UnitaryMargins ℓ ζ B (fun i ↦ unitaryMixScale t d i * mesh.left (j i)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let E := ((N : ℝ) + 1) * log 2
  obtain ⟨ζ, T, hz, hm⟩ := mix_log_margin ℓ ha hM (E := E + log 2)
    (add_nonneg (mul_nonneg (by positivity) h₂.le) h₂.le)
  refine ⟨ζ, T, hz, ?_⟩
  intro B t hB hT ht hs hoff d hd
  have hp (i : ι) : 0 < unitaryMixScale t d i := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  constructor
  · exact hm B t _ hB hT ht hs fun i ↦
      ⟨hp i, (hoff d hd i).trans (le_add_of_nonneg_right h₂.le)⟩
  · intro κ _ δ mesh j
    refine hm B t _ hB hT ht hs fun i ↦ ?_
    have hleft := zero_lt_one.trans_le (mesh.lower (j i))
    refine ⟨mul_pos (hp i) hleft, ?_⟩
    rw [log_mul (hp i).ne' hleft.ne', add_sub_right_comm]
    refine (abs_add_le _ _).trans (add_le_add (hoff d hd i) ?_)
    rw [abs_of_nonneg (log_nonneg (mesh.lower (j i)))]
    exact log_le_log hleft ((mesh.strict (j i)).le.trans (mesh.upper (j i)))

/-- A single offset range covers the supported tuples for all allowed shifts.
Every parent in that range and every frozen mesh scale share one margin. -/
theorem unitary_actual_mix_cover_margins {K : ι → Type} [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (q : ∀ i, (Ideal (𝓞 (K i)))⁰)
    (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) {R U a M : ℝ}
    (hR : 0 ≤ R) (hU : 0 ≤ U) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ (N : ℕ) (ζ T : ℝ), 0 < ζ ∧
      ∀ (B : ℝ) (c : UnitaryLabels q) (t u : ι → ℝ), 1 < B → T ≤ log B → ‖u‖ ≤ U →
        (∀ i, a ≤ t i / log B ∧ t i / log B ≤ M) →
        (∀ s, a ≤ ℓ s t / log B) →
        (∀ J : UnitaryTuple q, (∀ i, narrowClass (J i) = c i) → unitaryFree q J →
          ‖u - t + fun i ↦ log (idealNorm (J i))‖ ≤ R →
          ∃ d ∈ unitaryMixOffsets ι N, J ∈ unitaryMixParent q c t d) ∧
        ∀ d ∈ unitaryMixOffsets ι N, UnitaryMargins ℓ ζ B (unitaryMixScale t d) ∧
          ∀ {κ : Type} [Fintype κ] {δ : ℝ} (mesh : UnitaryMarkMesh κ δ) (j : ι → κ),
            UnitaryMargins ℓ ζ B (fun i ↦ unitaryMixScale t d i * mesh.left (j i)) := by
  obtain ⟨N, hcover⟩ := unitary_actual_mix_cover q hR hU
  obtain ⟨ζ, T, hz, hm⟩ := unitary_actual_mix_margins ℓ N ha hM
  refine ⟨N, ζ, T, hz, ?_⟩
  intro B c t u hB hT hu ht hs
  obtain ⟨hoff, hparent⟩ := hcover c t u hu
  exact ⟨hparent, hm B t hB hT ht hs hoff⟩

end Manin
