import Manin.UnitaryDivRatio
import Manin.UnitaryStrips
import Manin.UnitaryEnlarged

/-! §§19, 21 and 27 (v1 lines 5463–5527, 5775, 5803–5824 and 6445–6449).
Use the final fixed modulus after the enlargement for conductors in line 5775.
The estimates allow arbitrary fixed moduli with common rational prime support.
The support theorem treats the extension of one integral modulus to each
labelled field. Only the arithmetic lower scale margin is used. Partial
summation (lines 6450–6451), insertion restrictions (lines 6452–6454),
geometric slopes, depth and local contact savings enter separately. -/

namespace Manin

open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors symmDiff

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    {a b : ι → ℝ} {S : Finset ℕ} {ζ : ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)

omit [Fintype ι] in
/-- A common integral modulus with support exactly the prescribed rational
primes induces the required support at every label, including ramified ones. -/
theorem unitary_actual_cusp_support (n : ℕ)
    (hn : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ∣ n)
    (hq : ∀ i, (q i).val = Ideal.span {(n : 𝓞 (K i))}) :
    ∀ i, UnitaryRaySupport (q i) S := by
  intro i v
  rw [hq i, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    hn, and_iff_right (rationalPrimeBelow_prime v), ← Int.natCast_dvd_natCast,
    ← Ideal.mem_span_singleton, span_rationalPrimeBelow, Ideal.mem_comap, map_natCast]

include hi in
/-- The cutoff in the finite enumeration is redundant. Each coordinate is
already a nonzero integral ideal coprime to its fixed modulus. -/
theorem unitary_actual_cusp_mem (c : UnitaryLabels q) {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (J : UnitaryTuple q) :
    J ∈ (unitaryBoxes q I c X).filter (unitaryFree q) ↔
      (∀ i, narrowClass (J i) = c i ∧ idealNorm (J i) / X i ∈ I i) ∧
        Squarefree (∏ i, Ideal.absNorm (J i).val) := by
  rw [Finset.mem_filter, unitaryBoxes, Fintype.mem_piFinset]
  exact and_congr (forall_congr' fun i ↦
    unitary_mem_ray_box (unitary_interval_subset (hi i)) (hX i)) Iff.rfl

private theorem cusp_eventually (hz : 0 < ζ) {e : (ι → ℝ) → Prop}
    (he : ∀ᶠ X in atTop, e X) :
    ∀ᶠ B : ℝ in atTop, ∀ X : ι → ℝ, (∀ i, B ^ ζ ≤ X i) → e X := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp he
  have ht : ∀ᶠ B : ℝ in atTop, ∀ i, Y i ≤ B ^ ζ := Filter.eventually_all.mpr fun i ↦
    (tendsto_rpow_atTop hz).eventually (eventually_ge_atTop (Y i))
  exact ht.mono fun _ hB X hX ↦ hY X fun i ↦ (hB i).trans (hX i)

include h hp hi hs in
/-- Lemma 19.1 on admissible scales, with the deleted local factors written
out and each labelled field counted separately in the Euler product. -/
theorem unitary_actual_cusp_count {α : Type} {l : Filter α} (hz : 0 < ζ)
    (B : α → ℝ) (hB : Tendsto B l atTop) (c : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hX : ∀ᶠ x in l, ∀ i, B x ^ ζ ≤ X x i) :
    0 < unitaryScalar q a b S ∧
      Tendsto (fun x ↦ unitaryPopulation q I (unitaryFree q) (c x) (X x) /
        unitaryVolume (X x)) l (𝓝
          ((∏ i, (fullZetaResidue (K i) * ∏ p ∈ S, (unitaryLocalZeta (K i) p)⁻¹) /
            Nat.card (NarrowClass (q i)) * (b i - a i)) *
            ∏' p : UnitaryOutside S, unitarySieveFactor K p.val)) := by
  have ht : Tendsto X l atTop := by
    refine tendsto_atTop.2 fun Y ↦ ?_
    filter_upwards [hX, hB.eventually (cusp_eventually hz (eventually_ge_atTop Y))]
      with x hx hy
    exact hy (X x) hx
  refine ⟨unitary_scalar_pos q I hp hi S, ?_⟩
  have hd (i : ι) := unitary_ray_residue (hs i) (fullZetaResidue (K i))
  simpa only [unitaryScalar, unitaryBoxMain, unitaryRayDensity, hd] using
    unitary_vary_classes q I (unitary_scalar q I h hi hs) c ht

include h hp hi hs in
/-- The prime cost is uniform over all primes once the original scales are large. -/
theorem unitary_actual_cusp_prime (hz : 0 < ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℝ in atTop, ∀ (X : ι → ℝ), (∀ i, B ^ ζ ≤ X i) →
      ∀ (c : UnitaryLabels q) (p : ℕ), p.Prime →
        unitaryWeight q I (fun J ↦ p ∣ unitaryTupleNorm q J) c X ≤ C / p := by
  obtain ⟨C, hC, he⟩ := unitary_prime_weight q I h hp hi hs
  exact ⟨C, hC, cusp_eventually hz he⟩

include h hp hi hs in
/-- The logarithmic cost allows a varying cutoff without a postdivision margin. -/
theorem unitary_actual_cusp_log (hz : 0 < ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℝ in atTop, ∀ (X : ι → ℝ), (∀ i, B ^ ζ ≤ X i) →
      ∀ (c : UnitaryLabels q) (ν : ℝ), 0 ≤ ν →
        (∑ p ∈ (Finset.range (⌊B ^ ν⌋₊ + 1)).filter Nat.Prime,
          Real.log p * unitaryWeight q I (fun J ↦ p ∣ unitaryTupleNorm q J) c X) ≤
          C * (1 + ν * Real.log B) := by
  obtain ⟨C, hC, he⟩ := unitary_log_weight q I h hp hi hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [cusp_eventually hz he, eventually_ge_atTop 1] with B hb hB
  exact fun X hX c ν hν ↦ hb X hX c B ν hB hν

include h hp hi hs in
/-- The same comparison holds for translated classes and arbitrary endpoint
conventions on the fixed intervals. -/
theorem unitary_actual_cusp_strip (hz : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in atTop,
      ∀ (X : ι → ℝ), (∀ i, B ^ ζ ≤ X i) → ∀ (c : UnitaryLabels q)
        (δ : ℝ) (Y : ι → ℝ), 0 ≤ δ → δ ≤ 1 → X ≤ Y → (∀ i, Y i ≤ (1 + δ) * X i) →
        (((unitaryBoxes q I c X).filter (unitaryFree q) ∆
          (unitaryBoxes q I c Y).filter (unitaryFree q)).card : ℝ) /
          unitaryPopulation q I (unitaryFree q) c X ≤ C * δ + ε := by
  obtain ⟨C, hC, he⟩ := unitary_strip_relative q I h hp hi hs
  exact ⟨C, hC, fun ε hε ↦ cusp_eventually hz (he ε hε)⟩

include h hp hi hs in
/-- Full squarefree counts before collision exclusion. The class of every
component is translated by its actual divisor, which may group several primes. -/
theorem unitary_actual_cusp_division {α : Type} {l : Filter α} (D : α → UnitaryTuple q)
    (c : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hX : Tendsto (fun x ↦ unitaryDivScale q (D x) (X x)) l atTop) :
    Tendsto (fun x ↦ unitaryRatio q I (D x) (c x) (unitaryDivClass q (D x) (c x)) (X x))
      l (𝓝 1) ∧
    ∀ᶠ x in l, 0 < unitaryPopulation q I (unitaryFree q) (c x) (X x) ∧
      0 < unitaryPopulation q I (unitaryFree q) (unitaryDivClass q (D x) (c x))
        (unitaryDivScale q (D x) (X x)) ∧
      unitaryPopulation q I (unitaryFree q) (unitaryDivClass q (D x) (c x))
        (unitaryDivScale q (D x) (X x)) / unitaryPopulation q I (unitaryFree q) (c x) (X x) ≤
        2 * ∏ i, (idealNorm (D x i))⁻¹ :=
  ⟨unitary_ratio q I h hp hi hs D c _ X hX, unitary_ratio_bound q I h hp hi hs D c _ X hX⟩

include h hp hi hs in
/-- Relative loss inside the full divided box, before imposing any condition
on the size of the sum of reciprocal primes. -/
private theorem cusp_residual_loss :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y in atTop, ∀ (d : UnitaryLabels q) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime) →
      (unitaryPopulation q I (unitaryFree q) d Y -
        unitaryPopulation q I (unitaryResidual q P) d Y) /
        unitaryPopulation q I (unitaryFree q) d Y ≤ C * ∑ p ∈ P, (p : ℝ)⁻¹ := by
  obtain ⟨A, hA, hb⟩ := unitary_boxes_bound q I h
  let R := ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * A
  let M := unitaryScalar q a b S / 2
  have hM : 0 < M := half_pos (unitary_scalar_pos q I hp hi S)
  refine ⟨R / M, by dsimp [R]; positivity, ?_⟩
  filter_upwards [unitary_scalar_lower q I h hp hi hs,
    eventually_ge_atTop (fun _ : ι ↦ (1 : ℝ))] with Y hl hY
  intro d P hP
  have hy := fun i ↦ zero_lt_one.trans_le (hY i)
  have hv := unitary_volume_pos (X := Y) hy
  have hr := unitary_residual_bound q I hs hb hA P hP d Y hy
  rw [← sub_div, div_le_iff₀ hv] at hr
  rw [div_le_iff₀ ((mul_pos hM hv).trans (hl d))]
  apply hr.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl d).le (by dsimp [R]; positivity))
  change R * _ * _ ≤ R / M * _ * (M * _)
  rw [mul_mul_mul_comm, div_mul_cancel₀ _ hM.ne', mul_assoc]

include h hp hi hs in
/-- The collision loss in the original probability is bounded by the
reciprocal sum times the reciprocal product. No smallness assumption on
that sum is required. -/
theorem unitary_actual_cusp_loss {α : Type} {l : Filter α}
    (P : α → Finset ℕ) (hP : ∀ x, ∀ p ∈ P x, p.Prime ∧ p ∉ S)
    (v : ∀ x, ↥(P x) → UnitaryPlace K) (hv : ∀ x p, v x p ∈ unitaryLinearPlaces K p.val)
    (c : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hX : Tendsto (fun x ↦ unitaryDivScale q (unitaryPrescription q (v x)) (X x)) l atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in l,
      let D := unitaryPrescription q (v x)
      let d := unitaryDivClass q D (c x)
      let Y := unitaryDivScale q D (X x)
      unitaryPopulation q I (unitaryFree q) d Y /
        unitaryPopulation q I (unitaryFree q) (c x) (X x) -
        unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (v x p) J) (c x) (X x) ≤
        C * (∑ p ∈ P x, (p : ℝ)⁻¹) * ∏ p ∈ P x, (p : ℝ)⁻¹ := by
  obtain ⟨C, hC, he⟩ := cusp_residual_loss q I h hp hi hs
  have ht := (unitary_actual_cusp_division q I h hp hi hs
    (fun x ↦ unitaryPrescription q (v x)) c X hX).2
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [hX.eventually he, ht] with x hx hr
  let D := unitaryPrescription q (v x)
  let d := unitaryDivClass q D (c x)
  have hl := hx d (P x) (fun p hp' ↦ (hP x p hp').1)
  dsimp only [d, D] at hl
  have hsum : 0 ≤ ∑ p ∈ P x, (p : ℝ)⁻¹ :=
    Finset.sum_nonneg fun p _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hb := mul_le_mul hl hr.2.2 (div_nonneg hr.2.1.le hr.1.le) (mul_nonneg hC hsum)
  rw [div_mul_div_cancel₀ hr.2.1.ne', mul_mul_mul_comm C, Finset.prod_inv_distrib] at hb
  have hn : ∏ i, idealNorm (D i) = ∏ p ∈ P x, (p : ℝ) := by
    simpa only [unitaryTupleNorm, idealNorm, Nat.cast_prod] using
      congrArg (fun n : ℕ ↦ (n : ℝ)) (unitary_prescription_norm q hs (hP x) (v x) (hv x))
  dsimp only [D] at hn
  rw [hn, ← Finset.prod_inv_distrib, ← mul_assoc (C * 2)] at hb
  dsimp only [unitaryWeight, unitaryFree, unitaryResidual]
  rw [unitary_prescription_population q I hs (hP x) (v x) (hv x), ← sub_div]
  exact hb

include h hp hi hs in
/-- Prescriptions at distinct rational primes allow arbitrary repetitions of
the label. The exact count applies at every scale and the limit uses only
the final divided scales and reciprocal sum. -/
theorem unitary_actual_cusp_prescription {α : Type} {l : Filter α}
    (P : α → Finset ℕ) (hP : ∀ x, ∀ p ∈ P x, p.Prime ∧ p ∉ S)
    (v : ∀ x, ↥(P x) → UnitaryPlace K) (hv : ∀ x p, v x p ∈ unitaryLinearPlaces K p.val)
    (c : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hX : Tendsto (fun x ↦ unitaryDivScale q (unitaryPrescription q (v x)) (X x)) l atTop)
    (hr : Tendsto (fun x ↦ ∑ p ∈ P x, (p : ℝ)⁻¹) l (𝓝 0)) :
    (∀ x, unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (v x p) J) (c x) (X x) =
      unitaryPopulation q I (unitaryResidual q (P x))
        (unitaryDivClass q (unitaryPrescription q (v x)) (c x))
        (unitaryDivScale q (unitaryPrescription q (v x)) (X x)) /
        unitaryPopulation q I (unitaryFree q) (c x) (X x)) ∧
    Tendsto (fun x ↦ unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (v x p) J) (c x) (X x) /
      (∏ p ∈ P x, (p : ℝ)⁻¹)) l (𝓝 1) := by
  refine ⟨fun x ↦ ?_, unitary_div_weights q I h hp hi hs P hP v hv c X hX hr⟩
  dsimp only [unitaryWeight, unitaryFree, unitaryResidual]
  rw [unitary_prescription_population q I hs (hP x) (v x) (hv x)]
  rfl

include h hs in
/-- The common enlarged box accepts the actual divided tuples even when
the divided scales are small. An additional divisor can be imposed there. -/
theorem unitary_actual_cusp_enlarged :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ∉ S) →
      ∀ (v : ↥P → UnitaryPlace K), (∀ p, v p ∈ unitaryLinearPlaces K p.val) →
      ∀ (x : ↥P → ℝ), (∀ p, 0 < x p) → (∀ p, x p ≤ (p.val : ℝ)) →
      ∀ (c : UnitaryLabels q) (X : ι → ℝ), (∀ i, 0 < X i) → ∀ D : UnitaryTuple q,
        (((unitaryBoxes q I (unitaryDivClass q (unitaryPrescription q v) c)
          (unitaryDivScale q (unitaryPrescription q v) X)).filter
          (fun J ↦ ∀ i, (D i).val ∣ (J i).val)).card : ℝ) ≤
          C * (unitaryVolume X / ∏ p, x p) / unitaryTupleNorm q D := by
  obtain ⟨C, hC, hb⟩ := unitary_enlarged_bound q h
  refine ⟨C, hC, fun P hP v hv x hx he c X hX D ↦ ?_⟩
  have hu := unitary_enlarged_prescription q I c hs hP v hv x X hx he hX
  exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hu))).trans
    (hb (fun p ↦ (v p).1) x X hx hX D)

include h hp hi hs in
/-- Section 27, lines 6445–6449. For a finite deletion with product P and residual tuple M,
the original tuple has reciprocal count at most C times the reciprocal
volume, hence at most C times the reciprocal product of P and the residual
norms. No divided scale or collision estimate is needed for this upper bound. -/
theorem unitary_actual_cusp_deletion (hz : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ (X : ι → ℝ), (∀ i, B ^ ζ ≤ X i) →
      ∀ (c : UnitaryLabels q) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ∉ S) →
      ∀ (v : ↥P → UnitaryPlace K), (∀ p, v p ∈ unitaryLinearPlaces K p.val) →
      ∀ M : UnitaryTuple q,
        unitaryTimes q (unitaryPrescription q v) M ∈ (unitaryBoxes q I c X).filter (unitaryFree q) →
        unitaryResidual q P M ∧ (∀ i, idealNorm (M i) ≤ 2 * X i) ∧
        (unitaryPopulation q I (unitaryFree q) c X)⁻¹ ≤ C / unitaryVolume X ∧
        C / unitaryVolume X ≤ (C * 2 ^ Fintype.card ι) *
          (∏ p ∈ P, (p : ℝ)⁻¹) * ∏ i, (idealNorm (M i))⁻¹ := by
  let A := unitaryScalar q a b S / 2
  have hA : 0 < A := half_pos (unitary_scalar_pos q I hp hi S)
  refine ⟨A⁻¹, inv_pos.mpr hA, ?_⟩
  filter_upwards [cusp_eventually hz (unitary_scalar_lower q I h hp hi hs),
    cusp_eventually hz (eventually_ge_atTop (fun _ : ι ↦ (1 : ℝ)))] with B hl hb
  intro X hX c P hP v hv M hJ
  have hx := fun i ↦ zero_lt_one.trans_le (hb X hX i)
  have hvol := unitary_volume_pos (X := X) hx
  obtain ⟨hj, hf⟩ := Finset.mem_filter.mp hJ
  let D := unitaryPrescription q v
  have hn (i : ι) : idealNorm (D i) * idealNorm (M i) ≤ 2 * X i := by
    have hw := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hj i)).1
    rw [← idealNorm_multiplicative.2 (D i) (M i) (unitaryTimes q D M i) rfl]
    exact (mem_normWindow _ _ _).mp hw
  refine ⟨(unitary_prescription_free q hs hP v hv M).mp hf, fun i ↦ ?_, ?_, ?_⟩
  · exact (le_mul_of_one_le_left (zero_le_one.trans (one_le_idealNorm (M i)))
      (one_le_idealNorm (D i))).trans (hn i)
  · rw [div_eq_mul_inv, ← mul_inv]
    exact (inv_le_inv₀ ((mul_pos hA hvol).trans (hl X hX c)) (mul_pos hA hvol)).mpr
      (hl X hX c).le
  · have ht := Finset.prod_le_prod (s := Finset.univ) (fun i _ ↦ mul_nonneg
      (zero_le_one.trans (one_le_idealNorm (D i))) (zero_le_one.trans (one_le_idealNorm (M i))))
      (fun i _ ↦ hn i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at ht
    have hd : ∏ i, idealNorm (D i) = ∏ p ∈ P, (p : ℝ) := by
      simpa only [unitaryTupleNorm, idealNorm, Nat.cast_prod] using
        congrArg (fun n : ℕ ↦ (n : ℝ)) (unitary_prescription_norm q hs hP v hv)
    rw [hd] at ht
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, mul_assoc, mul_assoc, ← mul_inv,
      div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hA).le
    have hP' : 0 < ∏ p ∈ P, (p : ℝ) :=
      Finset.prod_pos fun p hp' ↦ Nat.cast_pos.mpr (hP p hp').1.pos
    have hM : 0 < ∏ i, idealNorm (M i) :=
      Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (one_le_idealNorm (M i))
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hvol (mul_pos hP' hM), one_mul]
    exact ht

end Manin
