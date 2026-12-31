import Manin.UnitaryPrescription
import Manin.UnitaryTupleBound

/-! §19, Lemma 19.2(2). Enlarge the exact divided boxes at the left
dyadic endpoints. Dropping class and lower endpoint restrictions leaves
a single unrestricted bound per label, valid even at small divided scales.
The constant therefore depends only on the fixed fields and moduli. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

variable {ι κ : Type} [Fintype κ]

/-- Every slot contributes its own denominator to its label. -/
noncomputable def unitaryEndpointScale (label : κ → ι) (x : κ → ℝ) (X : ι → ℝ) (i : ι) : ℝ :=
  X i / ∏ k, if label k = i then x k else 1

theorem unitary_endpoint_volume [Fintype ι] (label : κ → ι) (x : κ → ℝ) (X : ι → ℝ) :
    unitaryVolume (unitaryEndpointScale label x X) = unitaryVolume X / ∏ k, x k := by
  unfold unitaryVolume unitaryEndpointScale
  rw [Finset.prod_div_distrib,
    Finset.prod_comm (f := fun i k => if label k = i then x k else 1)]
  simp

private theorem denominator_pos (label : κ → ι) {x : κ → ℝ} (hx : ∀ k, 0 < x k) (i : ι) :
    0 < ∏ k, if label k = i then x k else (1 : ℝ) := by
  refine Finset.prod_pos fun k _ => ?_
  split
  · exact hx k
  · exact one_pos

variable [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰)

private noncomputable def unrestrictedBox (Y : ι → ℝ) : Finset (UnitaryTuple q) :=
  Fintype.piFinset fun i => normWindow (q i) (2 * Y i)

noncomputable def unitaryEnlarged (label : κ → ι) (x : κ → ℝ) (X : ι → ℝ) :
    Finset (UnitaryTuple q) :=
  unrestrictedBox q (unitaryEndpointScale label x X)

/-- The same enlarged box contains all choices of primes in the blocks
and all translated classes. Only the lower endpoint of each block is needed. -/
theorem unitary_enlarged_subset (I : ι → Set ℝ) (c : UnitaryLabels q) (label : κ → ι)
    {x p : κ → ℝ} {X : ι → ℝ} (hx : ∀ k, 0 < x k) (hp : ∀ k, x k ≤ p k)
    (hX : ∀ i, 0 < X i) :
    unitaryBoxes q I c (unitaryEndpointScale label p X) ⊆ unitaryEnlarged q label x X := by
  intro J hJ
  rw [unitaryBoxes, Fintype.mem_piFinset] at hJ
  rw [unitaryEnlarged, unrestrictedBox, Fintype.mem_piFinset]
  intro i
  have hy : unitaryEndpointScale label p X i ≤ unitaryEndpointScale label x X i := by
    apply div_le_div_of_nonneg_left (hX i).le (denominator_pos label hx i)
    refine Finset.prod_le_prod (fun k _ => ?_) fun k _ => ?_
    · split
      · exact (hx k).le
      · exact zero_le_one
    · split
      · exact hp k
      · exact le_rfl
  exact (mem_normWindow _ _ _).mpr (((mem_normWindow _ _ _).mp
    (Finset.mem_filter.mp (hJ i)).1).trans (mul_le_mul_of_nonneg_left hy zero_le_two))

theorem unitary_prescription_scale {S P : Finset ℕ} (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∉ S) (v : ↥P → UnitaryPlace K)
    (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val) (X : ι → ℝ) :
    unitaryDivScale q (unitaryPrescription q v) X =
      unitaryEndpointScale (fun p => (v p).1) (fun p => (p.val : ℝ)) X := by
  funext i
  simp only [unitaryDivScale, unitaryEndpointScale, idealNorm, unitaryPrescription,
    map_prod, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hi : i = (v p).1
  · subst i
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp (hv p)
    rw [unitary_atom_same q hs h₁ (hp _ p.property).2, if_pos rfl]
    exact congrArg Nat.cast h₂
  · rw [unitary_atom_ne q (v p) hi, map_one, Nat.cast_one, if_neg (Ne.symm hi)]

theorem unitary_enlarged_prescription (I : ι → Set ℝ) (c : UnitaryLabels q)
    {S P : Finset ℕ} (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∉ S) (v : ↥P → UnitaryPlace K)
    (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val) (x : ↥P → ℝ) (X : ι → ℝ)
    (hx : ∀ p, 0 < x p) (hb : ∀ p, x p ≤ (p.val : ℝ)) (hX : ∀ i, 0 < X i) :
    unitaryBoxes q I (unitaryDivClass q (unitaryPrescription q v) c)
      (unitaryDivScale q (unitaryPrescription q v) X) ⊆
        unitaryEnlarged q (fun p => (v p).1) x X := by
  rw [unitary_prescription_scale q hs hp v hv]
  exact unitary_enlarged_subset q I _ _ hx hb hX

private theorem unrestricted_div (D : UnitaryTuple q) (Y : ι → ℝ) :
    ((unrestrictedBox q Y).filter (fun J => ∀ i, (D i).val ∣ (J i).val)).card =
      (unrestrictedBox q (unitaryDivScale q D Y)).card := by
  have hm (M : UnitaryTuple q) : unitaryTimes q D M ∈ unrestrictedBox q Y ↔
      M ∈ unrestrictedBox q (unitaryDivScale q D Y) := by
    simp only [unrestrictedBox, Fintype.mem_piFinset, mem_normWindow, unitaryDivScale, unitaryTimes]
    refine forall_congr' fun i => ?_
    rw [idealNorm_multiplicative.2 (D i) (M i) _ rfl, ← mul_div_assoc,
      le_div_iff₀ (zero_lt_one.trans_le (one_le_idealNorm _)), mul_comm (idealNorm (M i))]
  symm
  refine Finset.card_bij (fun M _ => unitaryTimes q D M) ?_
    (fun _ _ _ _ h => unitary_times_inj q D h) ?_
  · intro M hM
    exact Finset.mem_filter.mpr ⟨(hm M).mpr hM, (unitary_times_exists q D _).mpr ⟨M, rfl⟩⟩
  · intro J hJ
    obtain ⟨h, hd⟩ := Finset.mem_filter.mp hJ
    obtain ⟨M, rfl⟩ := (unitary_times_exists q D J).mp hd
    exact ⟨M, (hm M).mp h, rfl⟩

theorem unitary_enlarged_bound (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type} [Fintype κ] (label : κ → ι) (x : κ → ℝ) (X : ι → ℝ),
      (∀ k, 0 < x k) → (∀ i, 0 < X i) → ∀ D : UnitaryTuple q,
      (((unitaryEnlarged q label x X).filter
        (fun J => ∀ i, (D i).val ∣ (J i).val)).card : ℝ) ≤
        C * (unitaryVolume X / ∏ k, x k) / unitaryTupleNorm q D := by
  choose B hb he using fun i => unitary_ray_linear (h i)
  refine ⟨∏ i, B i * 2, Finset.prod_pos fun i _ => mul_pos (hb i) zero_lt_two, ?_⟩
  intro κ _ label x X hx hX D
  let Y := unitaryDivScale q D (unitaryEndpointScale label x X)
  have hy (i : ι) : 0 < Y i :=
    div_pos (div_pos (hX i) (denominator_pos label hx i)) (zero_lt_one.trans_le (one_le_idealNorm _))
  rw [unitaryEnlarged, unrestricted_div, mul_div_assoc, ← unitary_endpoint_volume label,
    ← unitary_div_volume, unrestrictedBox, Fintype.card_piFinset, Nat.cast_prod,
    unitaryVolume, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  rw [mul_assoc]
  exact he i _ (mul_pos zero_lt_two (hy i))

theorem unitary_enlarged_card (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type} [Fintype κ] (label : κ → ι) (x : κ → ℝ) (X : ι → ℝ),
      (∀ k, 0 < x k) → (∀ i, 0 < X i) →
      ((unitaryEnlarged q label x X).card : ℝ) ≤ C * (unitaryVolume X / ∏ k, x k) := by
  obtain ⟨C, hc, hB⟩ := unitary_enlarged_bound q h
  refine ⟨C, hc, ?_⟩
  intro κ _ label x X hx hX
  let D : UnitaryTuple q := fun _ => ⟨1, one_ne_zero, isCoprime_one_left⟩
  simpa [unitaryTupleNorm, D] using hB label x X hx hX D

/-- Unused slots may be arbitrarily numerous. The empty prescription
recovers the unrestricted bound for the enlarged box. -/
theorem unitary_enlarged_unused (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type} [Fintype κ] (label : κ → ι) (x : κ → ℝ) (X : ι → ℝ),
      (∀ k, 0 < x k) → (∀ i, 0 < X i) →
      ∀ {S P : Finset ℕ}, (∀ i, UnitaryRaySupport (q i) S) →
      (∀ p ∈ P, Nat.Prime p ∧ p ∉ S) → ∀ v : ↥P → UnitaryPlace K,
      (∀ p, v p ∈ unitaryLinearPlaces K p.val) →
      (((unitaryEnlarged q label x X).filter (fun J => ∀ p, unitaryHits q (v p) J)).card : ℝ) ≤
        C * (unitaryVolume X / ∏ k, x k) * ∏ p ∈ P, (p : ℝ)⁻¹ := by
  obtain ⟨C, hc, hB⟩ := unitary_enlarged_bound q h
  refine ⟨C, hc, ?_⟩
  intro κ _ label x X hx hX S P hs hp v hv
  have hb := hB label x X hx hX (unitaryPrescription q v)
  simpa only [unitary_prescription_dvd q hs hp v hv, unitary_prescription_norm q hs hp v hv,
    Nat.cast_prod, Finset.prod_inv_distrib, div_eq_mul_inv] using hb

end Manin
