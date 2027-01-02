import Manin.UnitaryDyadicConvolution

/-! Provisional A140. §32, v1 lines 7447–7466 and 7494–7515.
For the admissible comparison the record includes the prime and frozen frame.
The original conditional laws use the entire prefix fibers. The last-contact
means are bounded by a common Hecke supremum. Cutoff removal is separate. -/

namespace Manin

open Finset Real

/-- The admissible comparison for retained residue weights. The pair saving `η`
is independent of the two cutoff exponents. The block threshold is uniform in
the prime, the finite groups, the records and their contact spaces. Only
positive-weight records need conditional probabilities of total mass one. -/
theorem unitary_admissible_contact (n f : ℕ) {δ δ' η : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hs : δ + δ' < 1 / 12) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → ∀ (Q C : ℝ), 2 ≤ Q → C ≤ Q →
      ∀ {R : Type} [Fintype R] {K S L : R → Type}
        [∀ r, Group (K r)] [∀ r, Fintype (K r)]
        [∀ r, Group (S r)] [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)]
        [∀ r, Fintype (L r)] {D : ∀ r, L r → Type}
        [∀ r a, Fintype (D r a)] [∀ r a, MulAction (K r) (D r a)]
        (q : R → ℝ) (red : ∀ r, K r →* S r) (H : ∀ r, Subgroup (K r))
        [∀ r, (H r).Normal] [∀ r a, MulAction.IsPretransitive (H r) (D r a)]
        (μ : ∀ r, Fin m → K r → ℝ) (y : ∀ r, K r) (c : ∀ r a, D r a)
        (φ : ∀ r a, D r a → ℝ) (w : R → ℝ) (ξ : ∀ r, L r → ℝ) (B : ℝ),
        (∀ r, Q ≤ q r) →
        (∀ r, (Fintype.card (K r) : ℝ) ≤ C * q r ^ ((n : ℝ) * f)) →
        (∀ r, UnitaryDyadicPair n (q r) η (red r)) →
        (∀ r, UnitaryDyadicTriple (q r) (H r)) →
        (∀ r b g, 0 ≤ μ r b g) → (∀ r, 0 < w r → ∀ b, ∑ g, μ r b g = 1) →
        (∀ r a d, 0 ≤ φ r a d) → (∀ r, 0 ≤ w r) → (∑ r, w r) = 1 →
        (∀ r a, 0 ≤ ξ r a) →
        (∀ r, ∑ a, ξ r a * ((∑ d, φ r a d) / Fintype.card (D r a)) ≤ B) →
        ∑ r, w r * ∑ a, ξ r a * ∑ x : Fin m → K r,
          (∏ b, unitaryResidueNu n δ δ' (q r) (red r) (μ r b) (x b)) *
            φ r a ((y r * unitaryContactProduct x)⁻¹ • c r a) ≤
          (1 + 2 * Q ^ (-1 / 4 : ℝ)) * B := by
  obtain ⟨N, hdyadic⟩ := unitary_dyadic_convolution n f hη
  refine ⟨N, ?_⟩
  intro m hm Q C hQ hC R _ K S L _ _ _ _ _ _ D _ _ q red H _ _ μ y c φ w ξ B
    hq hsize hpair htriple hμ hmass hφ hw hwSum hξ hB
  classical
  -- Extend the conditional laws by the point mass at the identity on null records.
  let ρ (r : R) (b : Fin m) : K r → ℝ :=
    if 0 < w r then μ r b else fun g ↦ if g = 1 then 1 else 0
  have hρ (r b g) : 0 ≤ ρ r b g := by
    by_cases hr : 0 < w r
    · simpa only [ρ, if_pos hr] using hμ r b g
    · simp only [ρ, if_neg hr]
      split <;> norm_num
  have htotal (r b) : ∑ g, ρ r b g = 1 := by
    by_cases hr : 0 < w r
    · simpa only [ρ, if_pos hr] using hmass r hr b
    · simp [ρ, hr]
  have hq₂ (r) := hQ.trans (hq r)
  have hcut (r b) := unitary_residue_cutoff (n := n) (red r) (ρ r b) (hρ r b) (htotal r b)
    (one_le_two.trans (hq₂ r)) hδ hδ' hs
  let ν (r : R) (b : Fin m) := unitaryResidueNu n δ δ' (q r) (red r) (ρ r b)
  refine le_trans (le_of_eq ?_) (unitary_contact_record_bound H ν y c φ w ξ
    (2 * Q ^ (-1 / 4 : ℝ)) B (fun r b ↦ (hcut r b).nonneg) ?_ hφ (by positivity) ?_
    hw hwSum hξ hB)
  · refine sum_congr rfl fun r _ ↦ ?_
    by_cases hr : 0 < w r
    · simp only [ν, ρ, if_pos hr]
    · simp only [le_antisymm (le_of_not_gt hr) (hw r), zero_mul]
  · exact fun r b ↦ (sum_le_sum fun g _ ↦ (hcut r b).le_original g).trans_eq (htotal r b)
  · intro r hpos g
    let p (b : Fin m) (x : K r) := ν r b x / ∑ z, ν r b z
    have hp (b) : UnitaryDyadicLaw n (q r) (red r) (p b) :=
      ⟨fun x ↦ div_nonneg ((hcut r b).nonneg x) (hpos b).le,
        (hcut r b).normalized_mass (hpos b).ne', (hcut r b).normalized (hpos b).ne'⟩
    have heq : unitaryContactConvolution (ν r) = unitaryContactConvolution p := by
      funext t
      simp only [unitaryContactConvolution, fun b ↦ (hp b).mass, div_one]
      rfl
    rw [heq]
    refine (hdyadic (q r) C (hq₂ r) (hC.trans (hq r)) (red r) (H r)
      (hsize r) (hpair r) (htriple r) hm p hp g).trans ?_
    have hrate := rpow_le_rpow_of_nonpos (zero_lt_two.trans_le hQ) (hq r)
      (by norm_num : (-1 / 4 : ℝ) ≤ 0)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate (by norm_num))
      (Nat.cast_nonneg _)

end Manin
