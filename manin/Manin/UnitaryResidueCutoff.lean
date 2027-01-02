import Manin.UnitaryScalePower

/-! Provisional A135. §§29–30, 32, v1 lines 6774–6789, 7105–7119 and
7447–7466. The input is the probability on an entire fixed record fiber.
The two cutoffs precede convolution. The density estimate is uniform in
the probabilities and reductions, including when they vary with the prime.
The number of blocks `N` and the group dimension `n` are independent. -/

namespace Manin

open Real Filter

variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq H]
    {n : ℕ} {δ δ' q : ℝ}

/-- Mass of a single residue under reduction. -/
noncomputable def unitaryResiduePush (red : G → H) (μ : G → ℝ) (y : H) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ red x = y), μ x

/-- The strict cutoff on the original residue masses. -/
noncomputable def unitaryResidueOmega (n : ℕ) (δ q : ℝ) (red : G → H) (μ : G → ℝ) :
    Finset H :=
  Finset.univ.filter (fun y ↦ q ^ (-(n : ℝ) + δ) < unitaryResiduePush red μ y)

/-- The mass outside the exceptional residues before the second cutoff. -/
noncomputable def unitaryResidueMass (n : ℕ) (δ q : ℝ) (red : G → H) (μ : G → ℝ) : ℝ :=
  ∑ x, if red x ∉ unitaryResidueOmega n δ q red μ then μ x else 0

/-- The unnormalized restriction, retaining equality at the second cutoff. -/
noncomputable def unitaryResidueNu (n : ℕ) (δ δ' q : ℝ) (red : G → H) (μ : G → ℝ)
    (x : G) : ℝ :=
  if q ^ (-δ') ≤ unitaryResidueMass n δ q red μ then
    if red x ∉ unitaryResidueOmega n δ q red μ then μ x else 0
  else 0

/-- The single-fiber conclusions needed for restriction before convolution. -/
structure UnitaryResidueCutoff (n : ℕ) (δ δ' q : ℝ) (red : G → H) (μ : G → ℝ) : Prop where
  card : ((unitaryResidueOmega n δ q red μ).card : ℝ) ≤ q ^ ((n : ℝ) - δ)
  nonneg : ∀ x, 0 ≤ unitaryResidueNu n δ δ' q red μ x
  le_original : ∀ x, unitaryResidueNu n δ δ' q red μ x ≤ μ x
  mass : (∑ x, unitaryResidueNu n δ δ' q red μ x) = 0 ∨
    q ^ (-δ') ≤ ∑ x, unitaryResidueNu n δ δ' q red μ x
  failed : ¬ q ^ (-δ') ≤ unitaryResidueMass n δ q red μ →
    unitaryResidueMass n δ q red μ < q ^ (-δ') ∧ unitaryResidueNu n δ δ' q red μ = 0
  normalized_mass : (∑ x, unitaryResidueNu n δ δ' q red μ x) ≠ 0 →
    (∑ x, unitaryResidueNu n δ δ' q red μ x / (∑ z, unitaryResidueNu n δ δ' q red μ z)) = 1
  normalized : (∑ x, unitaryResidueNu n δ δ' q red μ x) ≠ 0 → ∀ y,
    unitaryResiduePush red
      (fun x ↦ unitaryResidueNu n δ δ' q red μ x / (∑ z, unitaryResidueNu n δ δ' q red μ z))
      y ≤ q ^ (-(n : ℝ) + 1 / 12)

private lemma residue_card_aux (red : G → H) (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (htotal : ∑ x, μ x = 1) (hq : 0 < q) :
    ((unitaryResidueOmega n δ q red μ).card : ℝ) ≤ q ^ ((n : ℝ) - δ) := by
  have hsum : ∑ y, unitaryResiduePush red μ y = 1 :=
    (Finset.sum_fiberwise Finset.univ red μ).trans htotal
  have h := calc
    ((unitaryResidueOmega n δ q red μ).card : ℝ) * q ^ (-(n : ℝ) + δ) =
        ∑ _y ∈ unitaryResidueOmega n δ q red μ, q ^ (-(n : ℝ) + δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ unitaryResidueOmega n δ q red μ, unitaryResiduePush red μ y :=
      Finset.sum_le_sum fun _ hy ↦ (Finset.mem_filter.mp hy).2.le
    _ ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Finset.sum_nonneg fun x _ ↦ hμ x).trans_eq hsum
  rw [show -(n : ℝ) + δ = -((n : ℝ) - δ) by ring, rpow_neg hq.le, ← div_eq_mul_inv] at h
  exact (div_le_one (rpow_pos_of_pos hq _)).mp h

private lemma residue_normalized_aux (red : G → H) (μ : G → ℝ)
    (hle : ∀ x, unitaryResidueNu n δ δ' q red μ x ≤ μ x)
    (hq : 1 ≤ q) (hs : δ + δ' < 1 / 12)
    (hm : q ^ (-δ') ≤ ∑ x, unitaryResidueNu n δ δ' q red μ x) (y : H) :
    unitaryResiduePush red
      (fun x ↦ unitaryResidueNu n δ δ' q red μ x / (∑ z, unitaryResidueNu n δ δ' q red μ z))
      y ≤ q ^ (-(n : ℝ) + 1 / 12) := by
  have hp := zero_lt_one.trans_le hq
  have hbound : unitaryResiduePush red (unitaryResidueNu n δ δ' q red μ) y ≤
      q ^ (-(n : ℝ) + δ) := by
    by_cases hy : y ∈ unitaryResidueOmega n δ q red μ
    · unfold unitaryResiduePush
      rw [Finset.sum_eq_zero]
      · exact (rpow_pos_of_pos hp _).le
      · intro x hx
        simp [unitaryResidueNu, (Finset.mem_filter.mp hx).2, hy]
    · have hsmall : unitaryResiduePush red μ y ≤ q ^ (-(n : ℝ) + δ) :=
        le_of_not_gt (fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
      exact (Finset.sum_le_sum fun x _ ↦ hle x).trans hsmall
  unfold unitaryResiduePush
  rw [← Finset.sum_div]
  calc
    _ ≤ q ^ (-(n : ℝ) + δ) / q ^ (-δ') :=
      div_le_div₀ (rpow_pos_of_pos hp _).le hbound (rpow_pos_of_pos hp _) hm
    _ ≤ _ := by
      rw [← rpow_sub hp]
      exact rpow_le_rpow_of_exponent_le hq (by linarith)

/-- Restriction on one probability fiber with the two §30 thresholds. -/
theorem unitary_residue_cutoff (red : G → H) (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (htotal : ∑ x, μ x = 1) (hq : 1 ≤ q) (_hd : 0 < δ) (_hd' : 0 < δ')
    (hs : δ + δ' < 1 / 12) : UnitaryResidueCutoff n δ δ' q red μ := by
  have hmass : (∑ x, unitaryResidueNu n δ δ' q red μ x) = 0 ∨
      q ^ (-δ') ≤ ∑ x, unitaryResidueNu n δ δ' q red μ x := by
    by_cases hm : q ^ (-δ') ≤ unitaryResidueMass n δ q red μ
    · right
      simpa only [unitaryResidueNu, if_pos hm] using hm
    · left
      simp [unitaryResidueNu, hm]
  have hbounds (x : G) : 0 ≤ unitaryResidueNu n δ δ' q red μ x ∧
      unitaryResidueNu n δ δ' q red μ x ≤ μ x := by
    unfold unitaryResidueNu
    split_ifs <;> first | exact ⟨hμ x, le_rfl⟩ | exact ⟨le_rfl, hμ x⟩
  have hle := fun x ↦ (hbounds x).2
  refine ⟨residue_card_aux red μ hμ htotal (zero_lt_one.trans_le hq), fun x ↦ (hbounds x).1,
    hle, hmass, ?_, ?_, ?_⟩
  · intro hm
    exact ⟨lt_of_not_ge hm, funext fun x ↦ if_neg hm⟩
  · intro h
    rw [← Finset.sum_div, div_self h]
  · exact fun h ↦ residue_normalized_aux red μ hle hq hs (hmass.resolve_left h)

private lemma residue_decay_aux (N n : ℕ) {c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, exp (L ^ unitaryBlockWidth N) ≤ q →
      q ^ (-δ) ≤ c * L ^ (-(2 * (n : ℝ) + 4)) := by
  have hk : 0 < 2 * (n : ℝ) + 5 := by positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_atTop (unitary_gamma_pos N)).bound (div_pos hd hk),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).eventually (gt_mem_nhds hc)]
    with L hL hlog hsmall
  intro q hq
  have hL' := zero_lt_one.trans hL
  have hp := (exp_pos _).trans_le hq
  rw [Real.norm_of_nonneg (log_pos hL).le, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hk] at hlog
  calc
    _ ≤ L ^ (-(2 * (n : ℝ) + 5)) := by
      rw [rpow_def_of_pos hp, rpow_def_of_pos hL', exp_le_exp]
      linarith only [hlog, mul_le_mul_of_nonneg_left ((le_log_iff_exp_le hp).mpr hq) hd.le]
    _ = L ^ (-(1 : ℝ)) * L ^ (-(2 * (n : ℝ) + 4)) := by
      rw [← rpow_add hL']
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (by positivity)

/-- Uniform density on the full residue group for every prime above the dyadic base. -/
theorem unitary_residue_density (N n : ℕ) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ Q q : ℝ, exp (L ^ unitaryBlockWidth N) ≤ Q → Q ≤ q →
      ∀ (G H : Type) [Fintype G] [Fintype H] [DecidableEq H],
      ∀ (red : G → H) (μ : G → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
      c * q ^ (n : ℝ) ≤ (Fintype.card H : ℝ) →
      ((unitaryResidueOmega n δ q red μ).card : ℝ) / Fintype.card H ≤
        L ^ (-(2 * (n : ℝ) + 4)) := by
  filter_upwards [residue_decay_aux N n hd hc] with L hL
  intro Q q hQ hq G H _ _ _ red μ hμ htotal hcard
  have hp := (exp_pos _).trans_le (hQ.trans hq)
  have hden := mul_pos hc (rpow_pos_of_pos hp (n : ℝ))
  calc
    _ ≤ q ^ ((n : ℝ) - δ) / (c * q ^ (n : ℝ)) :=
      div_le_div₀ (rpow_pos_of_pos hp _).le (residue_card_aux red μ hμ htotal hp) hden hcard
    _ = q ^ (-δ) / c := by
      rw [show (n : ℝ) - δ = -δ + n by ring, rpow_add hp]
      exact mul_div_mul_right _ _ (rpow_pos_of_pos hp _).ne'
    _ ≤ _ := (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact hL q (hQ.trans hq))

/-- The last slot from A45 gives the same density bound at all admissible rounds. -/
theorem unitary_residue_last_density (N n : ℕ) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ s Q q : ℝ, 0 ≤ s → s ≤ (1 - unitaryScaleBeta N) * log L →
      UnitaryFullScale N 0 L s Q → Q ≤ q →
      ∀ (G H : Type) [Fintype G] [Fintype H] [DecidableEq H],
      ∀ (red : G → H) (μ : G → ℝ),
      (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 → c * q ^ (n : ℝ) ≤ (Fintype.card H : ℝ) →
      ((unitaryResidueOmega n δ q red μ).card : ℝ) / Fintype.card H ≤
        L ^ (-(2 * (n : ℝ) + 4)) := by
  filter_upwards [unitary_residue_density N n hd hc, unitary_scale_power N] with L hdensity hscale
  intro s Q q hs hf hQ
  exact hdensity Q q (hscale s Q hs hf hQ).1

end Manin
