import Manin.UnitaryActualCuspSmall
import Manin.UnitaryActualCuspLarge

/-! Provisional A86. Proposition 27.1, arXiv:2612.37749v1, §27 lines 6433–6480.

The witness family records the chosen deletions for each bad tuple. At a
fixed residual tuple, take the image of these witnesses and retain the
eligible insertions. Split by the presence of a prime at least B^δ. The
large branch requires the singleton choice in lines 6439–6443. Its upper
bound follows from the original box at the label of the inserted place.
For the other branch the stopping rule supplies the product range.

The geometric application must supply the forcing and witness cover, the
event comparison with local contact products, and the branch hypotheses.
In lines 6465–6473 the fixed plane, its height bound and the exceptional
integer from Lemma 23.2 belong to each residual contact coset and its
lattice. Several such lattices can share the same residual ideal tuple M.
The pointwise product bound below with one E for all small insertions at M
is stronger than the source's fiberwise estimate. To use the latter, apply
A84 separately on each fiber and average the uniform savings over the
residual contact law. This averaging step remains open here.

For a large prime the residual lattice must satisfy the index and gap
comparisons and the chart model. The full interval estimate can be averaged
over a common residual law for the insertions in that interval. Both
branches include the discarded chart in their contact bounds.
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

/-- Insertions selected at a given residual tuple, before the eligibility test. -/
noncomputable def unitaryCuspCandidates (bad : Finset (UnitaryTuple q))
    (witness : UnitaryTuple q → Finset (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K))
    (M : UnitaryTuple q) : Finset (UnitaryCuspInsertion K) :=
  ((bad.sigma witness).filter fun z ↦ z.2.1 = M).image fun z ↦ z.2.2

/-- The large-prime test in the deletion rule. -/
def unitaryCuspHasLarge (B δ : ℝ) (t : UnitaryCuspInsertion K) : Prop :=
  ∃ p ∈ t.1, B ^ δ ≤ (p : ℝ)

include hs in
private theorem cusp_single_box {B : ℝ} {X : ι → ℝ} {c : UnitaryLabels q}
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

private theorem cusp_combine_savings {B α β : ℝ} (hb : 1 < B)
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
/-- Combine the two insertion estimates and apply the multi-witness bound.
The constants are uniform in the box, residual tuple and selected events.
The small-prime hypothesis requires a single E per residual ideal tuple
bounding every eligible small insertion there. The source gives E per
residual lattice, so its application needs the fiberwise averaging described
above. The chart estimate is required only where a large-prime insertion
occurs, on the entire interval for each label. -/
theorem unitary_actual_cusp_combine (hz : 0 < ζ) (hd : 0 < δ) (he : 0 < ε)
    (hC₁ : 0 ≤ C₁) (hD₁ : 0 ≤ D₁) (hC₂ : 0 ≤ C₂) (hD₂ : 0 ≤ D₂)
    (hη : 0 < η) (hgap : η < min (δ / 4) (δ * min ε 1 / 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℝ in atTop, ∀ (X : ι → ℝ)
      (c : UnitaryLabels q) (bad : Finset (UnitaryTuple q)) (weight : UnitaryTuple q → ℝ)
      (witness : UnitaryTuple q → Finset (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K))
      (event : UnitaryTuple q → (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K) → ℝ)
      (contact : UnitaryTuple q → UnitaryCuspInsertion K → ℝ)
      (chart : UnitaryTuple q → (Σ _ : ℕ, UnitaryPlace K) → ℝ),
      (∀ i, B ^ ζ ≤ X i ∧ X i ≤ B ^ (1 / ζ)) →
      (∀ J ∈ bad, J ∈ (unitaryBoxes q I c X).filter (unitaryFree q) ∧
        weight J ≤ ∑ y ∈ witness J, event J y) →
      (∀ J ∈ bad, ∀ y ∈ witness J, y.2.1.Nonempty ∧
        (∀ p ∈ y.2.1, p.Prime ∧ p ∉ S) ∧
        (∀ p, y.2.2 p ∈ unitaryLinearPlaces K p.val) ∧
        J = unitaryTimes q (unitaryPrescription q y.2.2) y.1 ∧ event J y ≤ contact y.1 y.2) →
      (∀ J ∈ bad, ∀ y ∈ witness J, B ^ δ ≤ (∏ p ∈ y.2.1, (p : ℝ)) ∧
        (unitaryCuspHasLarge B δ y.2 → y.2.1.card = 1) ∧
        (¬unitaryCuspHasLarge B δ y.2 → (∏ p ∈ y.2.1, (p : ℝ)) < B ^ (2 * δ))) →
      (∀ M t, 0 ≤ contact M t) → (∀ M u, 0 ≤ chart M u) →
      (∀ M, (∀ i, idealNorm (M i) ≤ 2 * X i) →
        ∃ E : ℕ, 1 ≤ E ∧ (E : ℝ) ≤ B ^ D₁ ∧
          ∀ t ∈ (unitaryCuspCandidates q bad witness M).filter (unitaryCuspEligible q S M),
            ¬unitaryCuspHasLarge B δ t →
            contact M t ≤ ∏ p ∈ t.1, (if p ∣ E then C₁ else C₁ / p)) →
      (∀ M, (∀ i, idealNorm (M i) ≤ 2 * X i) →
        (∃ t ∈ (unitaryCuspCandidates q bad witness M).filter (unitaryCuspEligible q S M),
          unitaryCuspHasLarge B δ t) →
        ∀ n : ℕ, B ^ δ ≤ 2 * (2 : ℝ) ^ n → (2 : ℝ) ^ n ≤ 2 * B ^ (1 / ζ) →
          (∀ u ∈ unitaryCuspLargeBlock q S M n,
            contact M (unitaryCuspSingle u) ≤ chart M u + D₂ / u.1) ∧
          (∀ i : ι, Real.log ((2 : ℝ) ^ n) / (2 : ℝ) ^ n *
            (∑ u ∈ (unitaryCuspLargeBlock q S M n).filter (fun u ↦ u.2.1 = i),
              chart M u) ≤ C₂ * ((2 : ℝ) ^ n) ^ (-ε))) →
      (∑ J ∈ bad, weight J) / unitaryPopulation q I (unitaryFree q) c X ≤
        A * B ^ (-(η / 2)) := by
  obtain ⟨A, hA, hmass⟩ := unitary_actual_cusp_insertion q I h hp hi hs hz hη
  refine ⟨A, hA, ?_⟩
  filter_upwards [hmass, unitary_actual_cusp_small_insertion q (S := S) hd hC₁ hD₁,
    unitary_actual_cusp_large_insertion q (S := S) (ζ := ζ) hd he hC₂ hD₂,
    eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).eventually (eventually_ge_atTop 2)]
    with B hmass' hsmall hlarge hb hB
  intro X c bad weight witness event contact chart hx hcover hrec hclass hc hchart hplane hlat
  let R := unitaryCuspCandidates q bad witness
  refine hmass' X c bad weight witness event R contact hx hcover ?_ hc ?_
  · intro J hJ y hy
    exact ⟨Finset.mem_image.mpr ⟨⟨J, y⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨hJ, hy⟩, rfl⟩, rfl⟩, hrec J hJ y hy⟩
  intro M hm
  let V := (R M).filter (unitaryCuspEligible q S M)
  let f := fun t : UnitaryCuspInsertion K ↦ (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact M t
  have hselected (t : UnitaryCuspInsertion K) (ht : t ∈ V) :
      B ^ δ ≤ (∏ p ∈ t.1, (p : ℝ)) ∧
      (unitaryCuspHasLarge B δ t → t.1.card = 1 ∧
        (∏ p ∈ t.1, (p : ℝ)) ≤ 2 * B ^ (1 / ζ)) ∧
      (¬unitaryCuspHasLarge B δ t → (∏ p ∈ t.1, (p : ℝ)) < B ^ (2 * δ)) := by
    obtain ⟨ht', hel⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨J, y⟩, hz', rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨hjy, heq⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hJ, hy⟩ := Finset.mem_sigma.mp hjy
    obtain ⟨hl, hone, hu⟩ := hclass J hJ y hy
    refine ⟨hl, fun hbig ↦ ⟨hone hbig, ?_⟩, hu⟩
    have hbox := (hcover J hJ).1
    rw [(hrec J hJ y hy).2.2.2.1] at hbox
    exact cusp_single_box q I hs hel (hone hbig) (by rw [← heq]; exact hbox) fun i ↦ (hx i).2
  have hsm : ∑ t ∈ V.filter (fun t ↦ ¬unitaryCuspHasLarge B δ t), f t ≤
      B ^ (-(δ / 4)) := by
    obtain ⟨E, he', hE, hcost⟩ := hplane M hm
    let U := (R M).filter fun t ↦ ¬unitaryCuspHasLarge B δ t
    have heq : V.filter (fun t ↦ ¬unitaryCuspHasLarge B δ t) =
        U.filter (unitaryCuspEligible q S M) := by
      simp only [V, U, Finset.filter_filter, and_comm]
    rw [heq]
    refine hsmall E M U (contact M) he' hE fun t ht ↦ ?_
    obtain ⟨ht', hel⟩ := Finset.mem_filter.mp ht
    obtain ⟨hr, hnot⟩ := Finset.mem_filter.mp ht'
    have hv : t ∈ V := Finset.mem_filter.mpr ⟨hr, hel⟩
    exact ⟨hc M t, (hselected t hv).1, (hselected t hv).2.2 hnot, hcost t hv hnot⟩
  have hlg : ∑ t ∈ V.filter (unitaryCuspHasLarge B δ), f t ≤ B ^ (-(δ * min ε 1 / 2)) := by
    rcases (V.filter (unitaryCuspHasLarge B δ)).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Finset.sum_empty]
      exact Real.rpow_nonneg (zero_lt_one.trans hb).le _
    obtain ⟨t, ht⟩ := hne
    let U := (R M).filter (unitaryCuspHasLarge B δ)
    have heq : V.filter (unitaryCuspHasLarge B δ) = U.filter (unitaryCuspEligible q S M) := by
      simp only [V, U, Finset.filter_filter, and_comm]
    rw [heq]
    refine hlarge M U (contact M) (chart M) (hc M) (hchart M) ?_
      (hlat M hm ⟨t, Finset.mem_filter.mp ht⟩)
    intro u hu
    obtain ⟨hu', hel⟩ := Finset.mem_filter.mp hu
    obtain ⟨hr, hbig⟩ := Finset.mem_filter.mp hu'
    have hv : u ∈ V := Finset.mem_filter.mpr ⟨hr, hel⟩
    obtain ⟨hone, hup⟩ := (hselected u hv).2.1 hbig
    exact ⟨hone, (hselected u hv).1, hup⟩
  change ∑ t ∈ V, f t ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not V (unitaryCuspHasLarge B δ) f, add_comm]
  exact (add_le_add hsm hlg).trans (cusp_combine_savings hb hB)

end Manin
