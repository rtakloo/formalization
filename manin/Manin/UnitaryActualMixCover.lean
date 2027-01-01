import Manin.UnitaryActualCuspWeights

/-! §35, proof of Proposition `prop:mix`, v1 lines 7925–7938.
Fix one tuple of narrow classes and the truncated contribution `u`.
Enlarge the support to a fixed number of half-open dyadic parent boxes
in each coordinate. The bounds on `u`, the support of the height test
and the common contact factor are inputs. This counts the full parent
boxes before any mesh subdivision. The local contact laws, interior
margin, frame averages and cutoff removal are separate applications. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (q : ∀ i, (Ideal (𝓞 (K i)))⁰)

/-- The dyadic index of a positive norm includes the left endpoint. -/
theorem unitary_actual_mix_dyadic {x : ℝ} (hx : 0 < x) (k : ℤ) :
    x / (2 : ℝ) ^ k ∈ Set.Ico 1 2 ↔ k = ⌊Real.log x / Real.log 2⌋ := by
  have h₂ : 0 < (2 : ℝ) := by norm_num
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hk := zpow_pos h₂ k
  rw [Set.mem_Ico, one_le_div hk, div_lt_iff₀ hk, ← Real.log_le_log_iff hk hx,
    ← Real.log_lt_log_iff hx (mul_pos h₂ hk), Real.log_mul h₂.ne' hk.ne', Real.log_zpow]
  constructor
  · rintro ⟨hl, hu⟩
    refine le_antisymm (Int.le_floor.mpr ((le_div_iff₀ hlog).mpr hl)) ?_
    have h : Real.log x / Real.log 2 < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hlog]
      linarith
    exact Int.floor_le_iff.mpr h
  · intro he
    subst k
    have hl := (le_div_iff₀ hlog).mp (Int.floor_le (Real.log x / Real.log 2))
    have hu := (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one (Real.log x / Real.log 2))
    exact ⟨hl, by linarith⟩

/-- Use the same finite set of integer offsets from the dyadic index
of each target coordinate, for all targets and all truncated shifts. -/
noncomputable def unitaryMixOffsets (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

noncomputable def unitaryMixScale (t : ι → ℝ) (d : ι → ℤ) (i : ι) : ℝ :=
  (2 : ℝ) ^ (⌊t i / Real.log 2⌋ + d i)

noncomputable def unitaryMixParent (c : UnitaryLabels q) (t : ι → ℝ) (d : ι → ℤ) :
    Finset (UnitaryTuple q) :=
  (unitaryBoxes q (fun _ ↦ Set.Ico 1 2) c (unitaryMixScale t d)).filter (unitaryFree q)

theorem unitary_actual_mix_parent_mem (c : UnitaryLabels q) (t : ι → ℝ)
    (d : ι → ℤ) (J : UnitaryTuple q) :
    J ∈ unitaryMixParent q c t d ↔
      (∀ i, narrowClass (J i) = c i ∧
        ⌊t i / Real.log 2⌋ + d i = ⌊Real.log (idealNorm (J i)) / Real.log 2⌋) ∧
      unitaryFree q J := by
  rw [unitaryMixParent, Finset.mem_filter, unitaryBoxes, Fintype.mem_piFinset]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  have hI : Set.Ico (1 : ℝ) 2 ⊆ Set.Icc 1 2 := fun _ h ↦ ⟨h.1, h.2.le⟩
  have hp : 0 < unitaryMixScale t d i := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  rw [unitary_mem_ray_box (q := q i) hI hp]
  exact and_congr Iff.rfl (unitary_actual_mix_dyadic
    (zero_lt_one.trans_le (one_le_idealNorm (J i))) _)

/-- No tuple is counted twice, even on the dyadic boundaries. -/
theorem unitary_actual_mix_disjoint (c : UnitaryLabels q) (t : ι → ℝ) (N : ℕ) :
    Set.PairwiseDisjoint (↑(unitaryMixOffsets ι N)) (unitaryMixParent q c t) := by
  intro d _ e _ hne
  apply Finset.disjoint_left.mpr
  intro J hd he
  apply hne
  funext i
  have h₁ := (((unitary_actual_mix_parent_mem q c t d J).mp hd).1 i).2
  have h₂ := (((unitary_actual_mix_parent_mem q c t e J).mp he).1 i).2
  exact add_left_cancel (h₁.trans h₂.symm)

/-- The support bound and a bound for the truncated coordinates control
both the number of dyadic offsets and the logarithms of their scales. -/
theorem unitary_actual_mix_cover {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) :
    ∃ N : ℕ, ∀ (c : UnitaryLabels q) (t u : ι → ℝ), ‖u‖ ≤ U →
      (∀ d ∈ unitaryMixOffsets ι N, ∀ i,
        |Real.log (unitaryMixScale t d i) - t i| ≤ ((N : ℝ) + 1) * Real.log 2) ∧
      ∀ J : UnitaryTuple q, (∀ i, narrowClass (J i) = c i) → unitaryFree q J →
        ‖u - t + fun i ↦ Real.log (idealNorm (J i))‖ ≤ R →
        ∃ d ∈ unitaryMixOffsets ι N, J ∈ unitaryMixParent q c t d := by
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + U) / Real.log 2 + 1)
  refine ⟨N, fun c t u hu ↦ ⟨?_, ?_⟩⟩
  · intro d hd i
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd i)
    have hlo : -(N : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hl
    have hhi : (d i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
    have ha := (le_div_iff₀ hlog).mp (Int.floor_le (t i / Real.log 2))
    have hb := (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one (t i / Real.log 2))
    rw [unitaryMixScale, Real.log_zpow, Int.cast_add, abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hlo hlog.le]
    · linarith [mul_le_mul_of_nonneg_right hhi hlog.le, hlog]
  · intro J hc hf hj
    let d := fun i ↦ ⌊Real.log (idealNorm (J i)) / Real.log 2⌋ - ⌊t i / Real.log 2⌋
    have hparent : J ∈ unitaryMixParent q c t d := by
      refine (unitary_actual_mix_parent_mem q c t d J).mpr ⟨fun i ↦ ⟨hc i, ?_⟩, hf⟩
      dsimp [d]
      rw [add_comm, sub_add_cancel]
    refine ⟨d, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, hparent⟩
    have hu' := (pi_norm_le_iff_of_nonneg hU).mp hu i
    have hj' := (pi_norm_le_iff_of_nonneg hR).mp hj i
    change ‖u i - t i + Real.log (idealNorm (J i))‖ ≤ R at hj'
    rw [Real.norm_eq_abs, abs_le] at hu' hj'
    let x := Real.log (idealNorm (J i)) / Real.log 2
    let y := t i / Real.log 2
    have hxy : x - y ≤ (R + U) / Real.log 2 := by
      dsimp [x, y]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [hu'.1, hj'.2]) hlog.le
    have hyx : y - x ≤ (R + U) / Real.log 2 := by
      dsimp [x, y]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [hu'.2, hj'.1]) hlog.le
    change -(N : ℤ) ≤ ⌊x⌋ - ⌊y⌋ ∧ ⌊x⌋ - ⌊y⌋ ≤ (N : ℤ)
    constructor
    · have h : -(N : ℝ) ≤ (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one x, Int.floor_le y]
      exact_mod_cast h
    · have h : (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) ≤ (N : ℝ) := by
        linarith [Int.floor_le x, Int.lt_floor_add_one y]
      exact_mod_cast h

/-- The unrestricted count controls the whole enlarged support, including
the tuples on which the height test vanishes. The constant is independent
of the classes, target, and subdivision of the dyadic parents. -/
theorem unitary_actual_mix_mass (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (c : UnitaryLabels q) (t : ι → ℝ) (C : ℝ), 0 ≤ C →
      (∑ d ∈ unitaryMixOffsets ι N, ∑ J ∈ unitaryMixParent q c t d,
        C / (unitaryTupleNorm q J : ℝ)) ≤
      ((unitaryMixOffsets ι N).card : ℝ) * (A * C) := by
  obtain ⟨A, hA, hbound⟩ := unitary_boxes_bound q (fun _ ↦ Set.Ico 1 2) h
  refine ⟨A, hA, fun N c t C hC ↦ ?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  let D := unitaryMixScale t d
  have hD (i : ι) : 0 < D i := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hv := unitary_volume_pos hD
  let P := unitaryMixParent q c t d
  have hp : (P.card : ℝ) ≤ A * unitaryVolume D :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hbound c D hD)
  calc
    _ ≤ ∑ _J ∈ P, C / unitaryVolume D := by
      refine Finset.sum_le_sum fun J hJ ↦ div_le_div_of_nonneg_left hC hv ?_
      have hn : (unitaryTupleNorm q J : ℝ) = ∏ i, idealNorm (J i) := by
        simp only [unitaryTupleNorm, Nat.cast_prod, idealNorm]
      rw [hn]
      refine Finset.prod_le_prod (fun i _ ↦ (hD i).le) fun i _ ↦ ?_
      have hi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1 i
      have hI : Set.Ico (1 : ℝ) 2 ⊆ Set.Icc 1 2 := fun _ h ↦ ⟨h.1, h.2.le⟩
      exact (one_le_div (hD i)).mp ((unitary_mem_ray_box (q := q i) hI (hD i)).mp hi).2.1
    _ = (P.card : ℝ) * (C / unitaryVolume D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * unitaryVolume D * (C / unitaryVolume D) :=
      mul_le_mul_of_nonneg_right hp (div_nonneg hC hv.le)
    _ = A * C := by rw [mul_assoc, mul_div_cancel₀ _ hv.ne']

end Manin
