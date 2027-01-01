import Manin.UnitaryActualCuspCombine

/-! Provisional A90. Proposition 27.1, arXiv:2612.37749v1, lines 6445–6481.
The residual contact cosets of lines 5695–5699 and 5828–5834 carry a
common normalized product law, possibly with unequal weights, for each
residual ideal tuple. The lattice and the integer
of Lemma 23.2 (lines 6050–6060) may vary with the residual cosets. Apply
the small-product estimate separately there. For a large prime, assume the
full dyadic estimate of Theorem 23.1 (lines 6027–6044) at the residual
lattice, with the discarded mass included in the complementary bound.
The arithmetic estimate averages both insertions before summing over
residual ideals. The geometric forcing, contact law and event comparison,
index and gap transfer, fixed planes and chart estimates of lines 5924–5954
remain inputs.
-/

namespace Manin

open Filter NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    {a b : ι → ℝ} {S : Finset ℕ} {ζ δ ε C₁ D₁ C₂ D₂ η : ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)

private theorem cusp_fiber_sum {Z T : Type} (Ω : Finset Z) (μ : Z → ℝ)
    (hμ : ∀ z ∈ Ω, 0 ≤ μ z) (hprob : ∑ z ∈ Ω, μ z = 1)
    (V : Finset T) (a : T → ℝ) (f : Z → T → ℝ) {L : ℝ}
    (h : ∀ z ∈ Ω, (∑ t ∈ V, a t * f z t) ≤ L) :
    (∑ t ∈ V, a t * (∑ z ∈ Ω, μ z * f z t)) ≤ L := by
  calc
    _ = ∑ z ∈ Ω, μ z * (∑ t ∈ V, a t * f z t) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun t _ ↦
        mul_left_comm (a t) (μ z) (f z t)
    _ ≤ ∑ z ∈ Ω, μ z * L :=
      Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left (h z hz) (hμ z hz)
    _ = L := by rw [← Finset.sum_mul, hprob, one_mul]

include hs in
private theorem cusp_fiber_single_box {B : ℝ} {X : ι → ℝ} {c : UnitaryLabels q}
    {M : UnitaryTuple q} {t : UnitaryCuspInsertion K} (ht : unitaryCuspEligible q S M t)
    (hone : t.1.card = 1)
    (hbox : unitaryTimes q (unitaryPrescription q t.2) M ∈
      (unitaryBoxes q I c X).filter (unitaryFree q)) (hx : ∀ i, X i ≤ B ^ (1 / ζ)) :
    (∏ p ∈ t.1, (p : ℝ)) ≤ 2 * B ^ (1 / ζ) := by
  obtain ⟨P, v⟩ := t
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hone
  let r : ↥({p} : Finset ℕ) := ⟨p, Finset.mem_singleton_self p⟩
  let i := (v r).1
  let D := unitaryPrescription q v
  have hd : idealNorm (D i) = (p : ℝ) := by
    obtain ⟨hv, hn⟩ := Finset.mem_filter.mp (ht.2.2.1 r)
    have ha := unitary_atom_same q hs hv (ht.2.1 p r.property).2
    simp only [D, idealNorm, unitaryPrescription, map_prod, Nat.cast_prod]
    rw [Finset.prod_eq_single r]
    · rw [ha]
      exact congrArg Nat.cast hn
    · intro s _ hne
      exact (hne (Subtype.ext (Finset.mem_singleton.mp s.property))).elim
    · exact fun hnot ↦ (hnot (Finset.mem_univ r)).elim
  have hw := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hbox).1 i)).1
  have hnorm := (mem_normWindow _ _ _).mp hw
  rw [idealNorm_multiplicative.2 (D i) (M i) (unitaryTimes q D M i) rfl] at hnorm
  rw [Finset.prod_singleton, ← hd]
  exact (le_mul_of_one_le_right (zero_le_one.trans (one_le_idealNorm (D i)))
    (one_le_idealNorm (M i))).trans (hnorm.trans (mul_le_mul_of_nonneg_left (hx i) zero_le_two))

private theorem cusp_fiber_savings {B α β : ℝ} (hb : 1 < B)
    (hB : 2 ≤ B ^ (min α β - η)) :
    B ^ (-α) + B ^ (-β) ≤ B ^ (-η) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg (min_le_left α β))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg (min_le_right α β))
  calc
    _ ≤ 2 * B ^ (-min α β) := by
      rw [two_mul]
      exact add_le_add h₁ h₂
    _ ≤ B ^ (min α β - η) * B ^ (-min α β) :=
      mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (zero_lt_one.trans hb).le _)
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans hb), show min α β - η + -min α β = -η by ring]

include h hp hi hs in
/-- Average over the same finite residual law for all insertions at a tuple.
The event bound uses that average. The exceptional integer is common only
within an individual residual contact fiber. -/
theorem unitary_actual_cusp_fiber_average {Z : Type} (hz : 0 < ζ) (hd : 0 < δ) (he : 0 < ε)
    (hC₁ : 0 ≤ C₁) (hD₁ : 0 ≤ D₁) (hC₂ : 0 ≤ C₂) (hD₂ : 0 ≤ D₂)
    (hη : 0 < η) (hgap : η < min (δ / 4) (δ * min ε 1 / 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℝ in atTop, ∀ (X : ι → ℝ)
      (c : UnitaryLabels q) (bad : Finset (UnitaryTuple q)) (weight : UnitaryTuple q → ℝ)
      (witness : UnitaryTuple q → Finset (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K))
      (event : UnitaryTuple q → (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K) → ℝ)
      (Ω : UnitaryTuple q → Finset Z) (μ : UnitaryTuple q → Z → ℝ)
      (contact : UnitaryTuple q → Z → UnitaryCuspInsertion K → ℝ)
      (chart : UnitaryTuple q → Z → (Σ _ : ℕ, UnitaryPlace K) → ℝ),
      (∀ M, (∀ z ∈ Ω M, 0 ≤ μ M z) ∧ ∑ z ∈ Ω M, μ M z = 1) →
      (∀ i, B ^ ζ ≤ X i ∧ X i ≤ B ^ (1 / ζ)) →
      (∀ J ∈ bad, J ∈ (unitaryBoxes q I c X).filter (unitaryFree q) ∧
        weight J ≤ ∑ y ∈ witness J, event J y) →
      (∀ J ∈ bad, ∀ y ∈ witness J, y.2.1.Nonempty ∧
        (∀ p ∈ y.2.1, p.Prime ∧ p ∉ S) ∧
        (∀ p, y.2.2 p ∈ unitaryLinearPlaces K p.val) ∧
        J = unitaryTimes q (unitaryPrescription q y.2.2) y.1 ∧
        event J y ≤ ∑ z ∈ Ω y.1, μ y.1 z * contact y.1 z y.2) →
      (∀ J ∈ bad, ∀ y ∈ witness J, B ^ δ ≤ (∏ p ∈ y.2.1, (p : ℝ)) ∧
        (unitaryCuspHasLarge B δ y.2 → y.2.1.card = 1) ∧
        (¬unitaryCuspHasLarge B δ y.2 → (∏ p ∈ y.2.1, (p : ℝ)) < B ^ (2 * δ))) →
      (∀ M, ∀ z ∈ Ω M, ∀ t, 0 ≤ contact M z t) →
      (∀ M, ∀ z ∈ Ω M, ∀ u, 0 ≤ chart M z u) →
      (∀ M, (∀ i, idealNorm (M i) ≤ 2 * X i) → ∀ z ∈ Ω M,
        ∃ E : ℕ, 1 ≤ E ∧ (E : ℝ) ≤ B ^ D₁ ∧
          ∀ t ∈ (unitaryCuspCandidates q bad witness M).filter (unitaryCuspEligible q S M),
            ¬unitaryCuspHasLarge B δ t →
            contact M z t ≤ ∏ p ∈ t.1, (if p ∣ E then C₁ else C₁ / p)) →
      (∀ M, (∀ i, idealNorm (M i) ≤ 2 * X i) → ∀ z ∈ Ω M,
        (∃ t ∈ (unitaryCuspCandidates q bad witness M).filter (unitaryCuspEligible q S M),
          unitaryCuspHasLarge B δ t) →
        ∀ n : ℕ, B ^ δ ≤ 2 * (2 : ℝ) ^ n → (2 : ℝ) ^ n ≤ 2 * B ^ (1 / ζ) →
          (∀ u ∈ unitaryCuspLargeBlock q S M n,
            contact M z (unitaryCuspSingle u) ≤ chart M z u + D₂ / u.1) ∧
          (∀ i : ι, Real.log ((2 : ℝ) ^ n) / (2 : ℝ) ^ n *
            (∑ u ∈ (unitaryCuspLargeBlock q S M n).filter (fun u ↦ u.2.1 = i),
              chart M z u) ≤ C₂ * ((2 : ℝ) ^ n) ^ (-ε))) →
      (∑ J ∈ bad, weight J) / unitaryPopulation q I (unitaryFree q) c X ≤
        A * B ^ (-(η / 2)) := by
  obtain ⟨A, hA, hmass⟩ := unitary_actual_cusp_insertion q I h hp hi hs hz hη
  refine ⟨A, hA, ?_⟩
  filter_upwards [hmass, unitary_actual_cusp_small_insertion q (S := S) hd hC₁ hD₁,
    unitary_actual_cusp_large_insertion q (S := S) (ζ := ζ) hd he hC₂ hD₂,
    eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).eventually (eventually_ge_atTop 2)]
    with B hmass' hsmall hlarge hb hB
  intro X c bad weight witness event Ω μ contact chart hprob hx hcover hrec hclass hc hchart
    hplane hlat
  let R := unitaryCuspCandidates q bad witness
  let avg := fun (M : UnitaryTuple q) (t : UnitaryCuspInsertion K) ↦
    ∑ z ∈ Ω M, μ M z * contact M z t
  refine hmass' X c bad weight witness event R avg hx hcover ?_ ?_ ?_
  · intro J hJ y hy
    exact ⟨Finset.mem_image.mpr ⟨⟨J, y⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨hJ, hy⟩, rfl⟩, rfl⟩, hrec J hJ y hy⟩
  · intro M t
    exact Finset.sum_nonneg fun z hz' ↦ mul_nonneg ((hprob M).1 z hz') (hc M z hz' t)
  intro M hm
  refine cusp_fiber_sum (Ω M) (μ M) (hprob M).1 (hprob M).2
    ((R M).filter (unitaryCuspEligible q S M)) (fun t ↦ ∏ p ∈ t.1, (p : ℝ)⁻¹)
    (contact M) fun z hz' ↦ ?_
  let V := (R M).filter (unitaryCuspEligible q S M)
  let f := fun t : UnitaryCuspInsertion K ↦ (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact M z t
  have hselected (t : UnitaryCuspInsertion K) (ht : t ∈ V) :
      B ^ δ ≤ (∏ p ∈ t.1, (p : ℝ)) ∧
      (unitaryCuspHasLarge B δ t → t.1.card = 1 ∧
        (∏ p ∈ t.1, (p : ℝ)) ≤ 2 * B ^ (1 / ζ)) ∧
      (¬unitaryCuspHasLarge B δ t → (∏ p ∈ t.1, (p : ℝ)) < B ^ (2 * δ)) := by
    obtain ⟨ht', hel⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨J, y⟩, hmem, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨hjy, heq⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hJ, hy⟩ := Finset.mem_sigma.mp hjy
    obtain ⟨hl, hone, hu⟩ := hclass J hJ y hy
    refine ⟨hl, fun hbig ↦ ⟨hone hbig, ?_⟩, hu⟩
    have hbox := (hcover J hJ).1
    rw [(hrec J hJ y hy).2.2.2.1] at hbox
    exact cusp_fiber_single_box q I hs hel (hone hbig) (by rw [← heq]; exact hbox)
      fun i ↦ (hx i).2
  have hsm : ∑ t ∈ V.filter (fun t ↦ ¬unitaryCuspHasLarge B δ t), f t ≤
      B ^ (-(δ / 4)) := by
    obtain ⟨E, he', hE, hcost⟩ := hplane M hm z hz'
    let U := (R M).filter fun t ↦ ¬unitaryCuspHasLarge B δ t
    have heq : V.filter (fun t ↦ ¬unitaryCuspHasLarge B δ t) =
        U.filter (unitaryCuspEligible q S M) := by
      simp only [V, U, Finset.filter_filter, and_comm]
    rw [heq]
    refine hsmall E M U (contact M z) he' hE fun t ht ↦ ?_
    obtain ⟨ht', hel⟩ := Finset.mem_filter.mp ht
    obtain ⟨hr, hnot⟩ := Finset.mem_filter.mp ht'
    have hv : t ∈ V := Finset.mem_filter.mpr ⟨hr, hel⟩
    exact ⟨hc M z hz' t, (hselected t hv).1, (hselected t hv).2.2 hnot, hcost t hv hnot⟩
  have hlg : ∑ t ∈ V.filter (unitaryCuspHasLarge B δ), f t ≤ B ^ (-(δ * min ε 1 / 2)) := by
    rcases (V.filter (unitaryCuspHasLarge B δ)).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Finset.sum_empty]
      exact Real.rpow_nonneg (zero_lt_one.trans hb).le _
    obtain ⟨t, ht⟩ := hne
    let U := (R M).filter (unitaryCuspHasLarge B δ)
    have heq : V.filter (unitaryCuspHasLarge B δ) = U.filter (unitaryCuspEligible q S M) := by
      simp only [V, U, Finset.filter_filter, and_comm]
    rw [heq]
    refine hlarge M U (contact M z) (chart M z) (hc M z hz') (hchart M z hz') ?_
      (hlat M hm z hz' ⟨t, Finset.mem_filter.mp ht⟩)
    intro u hu
    obtain ⟨hu', hel⟩ := Finset.mem_filter.mp hu
    obtain ⟨hr, hbig⟩ := Finset.mem_filter.mp hu'
    have hv : u ∈ V := Finset.mem_filter.mpr ⟨hr, hel⟩
    obtain ⟨hone, hup⟩ := (hselected u hv).2.1 hbig
    exact ⟨hone, (hselected u hv).1, hup⟩
  change ∑ t ∈ V, f t ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not V (unitaryCuspHasLarge B δ) f, add_comm]
  exact (add_le_add hsm hlg).trans (cusp_fiber_savings hb hB)

end Manin
