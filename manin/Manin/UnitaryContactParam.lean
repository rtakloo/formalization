import Manin.UnitaryPrescription
import Manin.UnitarySquareTail
import Manin.UnitaryContactVariation

/-! §§21 and 35, v1 lines 5828–5834 and 7925–7931. For fixed active
rational primes, retain the label of each place of norm p. Recover the
squarefree tuple and reindex the finite sum with its reciprocal norm.
The geometric law supplies the eligible places and the conditional coset
average. Passage from finite products to the full measure is separate. -/

namespace Manin

open Filter Topology NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) {S P : Finset ℕ}
    (hs : ∀ i, UnitaryRaySupport (q i) S)

include hs

/-- Every prime of a squarefree tuple is outside the modulus and admits a
labeled place of norm p dividing the corresponding coordinate. -/
theorem unitary_contact_support (J : UnitaryTuple q) (hfree : unitaryFree q J) :
    ∀ p ∈ (unitaryTupleNorm q J).primeFactors, p.Prime ∧ p ∉ S ∧
      ∃ v ∈ unitaryLinearPlaces K p, unitaryHits q v J := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have ho : p ∉ S := fun h ↦ unitary_omitted_not_dvd q hs hprime h J hd
  have hn := Nat.squarefree_iff_prime_squarefree.mp hfree p hprime
  rw [← pow_two] at hn
  exact ⟨hprime, ho, (unitary_unique_hit q hs hprime ho J hn hd).exists⟩

/-- A squarefree tuple with exactly the supported primes is the product of
the indicated atoms. The uniqueness compares places including their labels. -/
theorem unitary_contact_parameter (J : UnitaryTuple q) (hfree : unitaryFree q J)
    (hP : (unitaryTupleNorm q J).primeFactors = P)
    (hgeo : ∀ p ∈ P, p.Prime ∧ p ∉ S ∧
      ∃ v ∈ unitaryLinearPlaces K p, unitaryHits q v J) :
    ∃! v : ↥P → UnitaryPlace K, (∀ p, v p ∈ unitaryLinearPlaces K p.val) ∧
      unitaryPrescription q v = J := by
  have hp : ∀ p ∈ P, p.Prime ∧ p ∉ S := fun p h ↦
    ⟨(hgeo p h).1, (hgeo p h).2.1⟩
  choose v hv using fun p : ↥P ↦ (hgeo p.val p.property).2.2
  have hv' : ∀ p, v p ∈ unitaryLinearPlaces K p.val := fun p ↦ (hv p).1
  have hd := (unitary_prescription_dvd q hs hp v hv' J).mpr fun p ↦ (hv p).2
  obtain ⟨M, hM⟩ := (unitary_times_exists q _ J).mp hd
  have hn : unitaryTupleNorm q M = 1 := by
    have he := congrArg (unitaryTupleNorm q) hM
    rw [unitary_times_norm, unitary_prescription_norm q hs hp v hv',
      ← Nat.prod_primeFactors_of_squarefree hfree, hP] at he
    exact Nat.eq_of_mul_eq_mul_left
      (Finset.prod_pos fun p h ↦ (hp p h).1.pos) (he.trans (mul_one _).symm)
  have h₁ : ∀ i, (M i).val = 1 := by
    have hpos (i : ι) : 1 ≤ Ideal.absNorm (M i).val :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (M i).property.1)
    intro i
    have hi := (Finset.prod_eq_one_iff_of_one_le' (fun j _ ↦ hpos j)).mp hn i
      (Finset.mem_univ i)
    exact (Ideal.absNorm_eq_one_iff.mp hi).trans Ideal.one_eq_top.symm
  refine ⟨v, ⟨hv', ?_⟩, ?_⟩
  · rw [← hM]
    exact funext fun i ↦ Subtype.ext (by
      change (unitaryPrescription q v i).val = (unitaryPrescription q v i).val * (M i).val
      rw [h₁, mul_one])
  · rintro w ⟨hw, hwJ⟩
    have hw' := (unitary_prescription_dvd q hs hp w hw J).mp
      (fun i ↦ by rw [hwJ])
    funext p
    have hprime := (hp p.val p.property).1
    have hno := Nat.squarefree_iff_prime_squarefree.mp hfree p.val hprime
    rw [← pow_two] at hno
    have hpJ : p.val ∈ (unitaryTupleNorm q J).primeFactors := hP.symm ▸ p.property
    exact (unitary_unique_hit q hs hprime (hp p.val p.property).2 J hno
      (Nat.dvd_of_mem_primeFactors hpJ)).unique ⟨hw p, hw' p⟩ (hv p)

/-- A choice of one degree-one place at each active prime has no collision
and introduces no additional prime factor. -/
theorem unitary_contact_prescribed (hp : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (v : ↥P → UnitaryPlace K) (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val) :
    unitaryFree q (unitaryPrescription q v) ∧
      (unitaryTupleNorm q (unitaryPrescription q v)).primeFactors = P := by
  have hprime : ∀ p ∈ P, p.Prime := fun p h ↦ (hp p h).1
  have hn := unitary_prescription_norm q hs hp v hv
  refine ⟨?_, by rw [hn, Nat.primeFactors_prod hprime]⟩
  let M : UnitaryTuple q := fun _ ↦ ⟨1, one_ne_zero, isCoprime_one_left⟩
  have hM : unitaryTupleNorm q M = 1 := by simp [unitaryTupleNorm, M]
  have hf := (unitary_prescription_free q hs hp v hv M).mpr
    ⟨by rw [hM]; exact squarefree_one, fun p h ↦ by
      rw [hM]
      exact fun hd ↦ (hp p h).1.ne_one (Nat.eq_one_of_dvd_one hd)⟩
  rwa [unitary_times_norm, hM, mul_one] at hf

/-- The retained tag is integral off P, with the selected labeled place
at each prime of P. -/
def unitaryRetainedTag (v : ↥P → UnitaryPlace K) (p : ℕ) : Option (Option (UnitaryPlace K)) :=
  if h : p ∈ P then some (some (v ⟨p, h⟩)) else none

/-- The reciprocal norm comes from the active factors only. The numerator
includes the integral mass at every prime of the finite product. -/
theorem unitary_contact_retained_mass (hp : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (v : ↥P → UnitaryPlace K) (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val)
    (k : ℕ → ℝ) (T : Finset ℕ) (hPT : P ⊆ T) :
    ∏ p ∈ T, unitaryReplacementMass p (k p) (unitaryRetainedTag v p) =
      (∏ p ∈ T, k p) / (unitaryTupleNorm q (unitaryPrescription q v) : ℝ) := by
  let d (p : ℕ) : ℝ := if p ∈ P then p else 1
  have hd : ∏ p ∈ T, d p = (unitaryTupleNorm q (unitaryPrescription q v) : ℝ) := by
    rw [unitary_prescription_norm q hs hp v hv, Nat.cast_prod,
      ← Finset.prod_subset hPT (fun p _ h ↦ show d p = 1 by simp [d, h])]
    exact Finset.prod_congr rfl fun p h ↦ by simp [d, h]
  rw [← hd, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p ∈ P <;> simp [unitaryRetainedTag, h, unitaryReplacementMass,
    unitaryContactMass, d]

/-- Retain precisely the labeled choices whose tuple lies in the given
finite box. The box can impose narrow classes and dyadic norm bounds. -/
noncomputable def unitaryRetainedChoices (P : Finset ℕ) (B : Finset (UnitaryTuple q)) :
    Finset (↥P → UnitaryPlace K) :=
  (Fintype.piFinset fun p : ↥P ↦ unitaryLinearPlaces K p.val).filter
    fun v ↦ unitaryPrescription q v ∈ B

/-- The geometric input identifies the conditional coset average on each
retained choice with its value at the prescribed tuple. The tuple weight
is then the same one used in the centered frame sum. -/
theorem unitary_contact_box_reindex (hp : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (B : Finset (UnitaryTuple q)) (k : ℕ → ℝ) (T : Finset ℕ) (hPT : P ⊆ T)
    (a : (↥P → UnitaryPlace K) → ℂ) (g : UnitaryTuple q → ℂ)
    (hgeo : ∀ v ∈ unitaryRetainedChoices q P B, a v = g (unitaryPrescription q v)) :
    ∑ v ∈ unitaryRetainedChoices q P B,
        ((∏ p ∈ T, unitaryReplacementMass p (k p) (unitaryRetainedTag v p) : ℝ) : ℂ) * a v =
      ∑ J ∈ B.filter (fun J ↦ unitaryFree q J ∧ (unitaryTupleNorm q J).primeFactors = P),
        (((∏ p ∈ T, k p) / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) * g J := by
  have hm (v : ↥P → UnitaryPlace K) :
      v ∈ unitaryRetainedChoices q P B ↔
        (∀ p, v p ∈ unitaryLinearPlaces K p.val) ∧ unitaryPrescription q v ∈ B := by
    rw [unitaryRetainedChoices, Finset.mem_filter, Fintype.mem_piFinset]
  refine Finset.sum_bij (fun v _ ↦ unitaryPrescription q v) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv', hB⟩ := (hm v).mp hv
    exact Finset.mem_filter.mpr ⟨hB, unitary_contact_prescribed q hs hp v hv'⟩
  · intro v hv w hw he
    have hv' := ((hm v).mp hv).1
    obtain ⟨hf, hP⟩ := unitary_contact_prescribed q hs hp v hv'
    have hsup := unitary_contact_support q hs _ hf
    rw [hP] at hsup
    exact (unitary_contact_parameter q hs _ hf hP hsup).unique
      ⟨hv', rfl⟩ ⟨((hm w).mp hw).1, he.symm⟩
  · intro J hJ
    obtain ⟨hB, hf, hP⟩ := Finset.mem_filter.mp hJ
    have hsup := unitary_contact_support q hs _ hf
    rw [hP] at hsup
    obtain ⟨v, ⟨hv, he⟩, _⟩ := unitary_contact_parameter q hs J hf hP hsup
    exact ⟨v, (hm v).mpr ⟨hv, he.symm ▸ hB⟩, he⟩
  · intro v hv
    rw [unitary_contact_retained_mass q hs hp v ((hm v).mp hv).1 k T hPT, hgeo v hv]

/-- At a fixed coordinate, only the places with that label contribute
to the logarithm of its norm. -/
theorem unitary_contact_log_norm (hp : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (v : ↥P → UnitaryPlace K) (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val) (i : ι) :
    Real.log (idealNorm (unitaryPrescription q v i)) =
      ∑ p : P, if i = (v p).1 then Real.log (p.val : ℝ) else 0 := by
  let f (p : ↥P) := idealNorm (unitaryAtom q (v p) i)
  have he : idealNorm (unitaryPrescription q v i) = ∏ p : P, f p := by
    simp only [idealNorm, unitaryPrescription, map_prod, Nat.cast_prod, f]
  rw [he, Real.log_prod _ _ (fun p _ ↦
    (zero_lt_one.trans_le (one_le_idealNorm (unitaryAtom q (v p) i))).ne')]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨ha, hn⟩ := Finset.mem_filter.mp (hv p)
  by_cases hi : i = (v p).1
  · subst i
    rw [if_pos rfl]
    simp only [f, idealNorm, unitary_atom_same q hs ha (hp _ p.property).2]
    exact congrArg (fun n : ℕ ↦ Real.log (n : ℝ)) hn
  · rw [if_neg hi]
    simp only [f, idealNorm, unitary_atom_ne q (v p) hi, map_one, Nat.cast_one, Real.log_one]

/-- The active sets actually occurring in the squarefree part of the box. -/
noncomputable def unitaryRetainedSupports (B : Finset (UnitaryTuple q)) : Finset (Finset ℕ) :=
  (B.filter (unitaryFree q)).image fun J ↦ (unitaryTupleNorm q J).primeFactors

/-- Sum the fixed-support identities over the whole finite box. The geometric
inputs give the local height shifts and the conditional coset averages.
The product of the integral masses is common to all supports. -/
theorem unitary_contact_whole_box (B : Finset (UnitaryTuple q)) (k : ℕ → ℝ)
    (T : Finset ℕ) (hT : ∀ P ∈ unitaryRetainedSupports q B, P ⊆ T)
    (u t : ι → ℝ) (ψ : (ι → ℝ) → ℂ)
    (height : ∀ P : Finset ℕ, (↥P → UnitaryPlace K) → ι → ℝ)
    (a : ∀ P : Finset ℕ, (↥P → UnitaryPlace K) → ℂ) (g : UnitaryTuple q → ℂ)
    (hheight : ∀ P ∈ unitaryRetainedSupports q B, ∀ v ∈ unitaryRetainedChoices q P B,
      ∀ i, height P v i = ∑ p : P, if i = (v p).1 then Real.log (p.val : ℝ) else 0)
    (hcoset : ∀ P ∈ unitaryRetainedSupports q B, ∀ v ∈ unitaryRetainedChoices q P B,
      a P v = g (unitaryPrescription q v)) :
    ∑ P ∈ unitaryRetainedSupports q B, ∑ v ∈ unitaryRetainedChoices q P B,
      ((∏ p ∈ T, unitaryReplacementMass p (k p) (unitaryRetainedTag v p) : ℝ) : ℂ) *
        (ψ (u - t + height P v) * a P v) =
      ∑ J ∈ B.filter (unitaryFree q),
        (((∏ p ∈ T, k p) / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
          ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J := by
  let key (J : UnitaryTuple q) := (unitaryTupleNorm q J).primeFactors
  let test (J : UnitaryTuple q) := ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J
  let weight (J : UnitaryTuple q) := (((∏ p ∈ T, k p) / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ)
  have hmap : ∀ J ∈ B.filter (unitaryFree q), key J ∈ unitaryRetainedSupports q B :=
    fun J hJ ↦ Finset.mem_image_of_mem key hJ
  simp only [mul_assoc]
  change _ = ∑ J ∈ B.filter (unitaryFree q), weight J * test J
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun J ↦ weight J * test J)]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hP
  have hp : ∀ p ∈ key J, p.Prime ∧ p ∉ S := fun p h ↦ by
    have hsup := unitary_contact_support q hs J (Finset.mem_filter.mp hJ).2 p h
    exact ⟨hsup.1, hsup.2.1⟩
  have hgeo : ∀ v ∈ unitaryRetainedChoices q (key J) B,
      ψ (u - t + height (key J) v) * a (key J) v = test (unitaryPrescription q v) := by
    intro v hv
    have hv' : ∀ p, v p ∈ unitaryLinearPlaces K p.val :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
    have he : height (key J) v = fun i ↦ Real.log (idealNorm (unitaryPrescription q v i)) :=
      funext fun i ↦ (hheight _ hP v hv i).trans
        (unitary_contact_log_norm q hs hp v hv' i).symm
    rw [he, hcoset _ hP v hv]
  rw [unitary_contact_box_reindex q hs hp B k T (hT _ hP) _ test hgeo,
    Finset.filter_filter]

/-- Identify the exhausted contribution on a fixed finite box and active
set. The limit of the integral masses and the identification of the
exhausted geometric evaluation are supplied separately. -/
theorem unitary_contact_box_exhaustion (hp : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (B : Finset (UnitaryTuple q)) (k : ℕ → ℝ) (T : ℕ → Finset ℕ)
    (hPT : ∀ᶠ n in atTop, P ⊆ T n) {C : ℝ}
    (hprod : Tendsto (fun n ↦ ∏ p ∈ T n, k p) atTop (𝓝 C))
    (a : (↥P → UnitaryPlace K) → ℂ) (g : UnitaryTuple q → ℂ)
    (hgeo : ∀ v ∈ unitaryRetainedChoices q P B, a v = g (unitaryPrescription q v))
    {z : ℂ} (hz : Tendsto (fun n ↦ ∑ v ∈ unitaryRetainedChoices q P B,
      ((∏ p ∈ T n, unitaryReplacementMass p (k p) (unitaryRetainedTag v p) : ℝ) : ℂ) * a v)
      atTop (𝓝 z)) :
    z = ∑ J ∈ B.filter (fun J ↦ unitaryFree q J ∧ (unitaryTupleNorm q J).primeFactors = P),
      ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) * g J := by
  refine tendsto_nhds_unique hz ?_
  refine (tendsto_finset_sum
    (B.filter fun J ↦ unitaryFree q J ∧ (unitaryTupleNorm q J).primeFactors = P) fun J _ ↦
    (tendsto_ofReal_iff.mpr (hprod.div_const (unitaryTupleNorm q J : ℝ))).mul_const
      (g J)).congr' ?_
  filter_upwards [hPT] with n hn
  exact (unitary_contact_box_reindex q hs hp B k (T n) hn a g hgeo).symm

end Manin
