import Manin.UnitaryRamification
import Manin.UnitaryRestore

/-! A11. Contract each character's finite exceptional set to the base
field, and enlarge a prescribed set by the union of those contractions. -/

namespace Manin

open NumberField IsDedekindDomain
open scoped nonZeroDivisors Classical

noncomputable def unitaryBelow (F : Type) [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K] (v : HeightOneSpectrum (𝓞 K)) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨v.asIdeal.under (𝓞 F), v.isPrime.comap _, fun h => v.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)⟩

theorem unitaryBelow_dvd (F : Type) [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K] (v : HeightOneSpectrum (𝓞 K))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    v.asIdeal ∣ (primeModulus K S).val ↔ unitaryBelow F v ∈ S := by
  rw [dvd_primeModulus_iff K S v.asIdeal v.prime]
  constructor
  · rintro ⟨w, hw, he⟩
    rw [show unitaryBelow F v = w from HeightOneSpectrum.ext he]
    exact hw
  · exact fun h => ⟨unitaryBelow F v, h, rfl⟩

theorem unitary_modulus_mono {F : Type} [Field F] [NumberField F]
    (K : Type) [Field K] [NumberField K] [Algebra F K]
    {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    UnitaryNested (primeModulus K S) (primeModulus K T) := by
  intro P hp hd
  obtain ⟨v, hv, he⟩ := (dvd_primeModulus_iff K S P hp).mp hd
  exact (dvd_primeModulus_iff K T P hp).mpr ⟨v, h hv, he⟩

variable {ι : Type} (F : Type) [Field F] [NumberField F]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]

omit [NumberField F] in
/-- For an empty family the initial set already works. -/
theorem unitary_common_empty [IsEmpty ι] (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∀ U, S ⊆ U → ∀ i, NarrowUnramified (primeModulus (E i) U) (χ i) :=
  fun _ _ i => isEmptyElim i

variable [Fintype ι]

private theorem collect_below (R : ∀ i, Finset (HeightOneSpectrum (𝓞 (E i))))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i, ∀ v ∈ R i, v.asIdeal ∣ (primeModulus (E i) U).val := by
  refine ⟨S ∪ Finset.univ.biUnion (fun i => (R i).image (unitaryBelow F)),
    Finset.subset_union_left, fun U hU i v hv => ?_⟩
  apply (unitaryBelow_dvd F v U).mpr
  exact hU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hv⟩))

/-- The finite set depends on the given family of characters. -/
theorem unitary_common_support (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i, NarrowUnramified (primeModulus (E i) U) (χ i) := by
  choose R hR using fun i => unitary_finite_ramification (hc i) (hn i)
  obtain ⟨T, hS, hT⟩ := collect_below F E R S
  exact ⟨T, hS, fun U hU i => hR i _ (hT U hU i)⟩

/-- Cover each individual comparison modulus, including any extra
primes used for its local normalization. -/
theorem unitary_common_cover (q : ∀ i, (Ideal (𝓞 (E i)))⁰)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i, UnitaryNested (q i) (primeModulus (E i) U) := by
  let R := fun i => (unitaryExtra 1 (q i)).image narrowPlace
  obtain ⟨T, hS, hT⟩ := collect_below F E R S
  refine ⟨T, hS, fun U hU i P hp hd => ?_⟩
  let p : PrimeAway (1 : (Ideal (𝓞 (E i)))⁰) :=
    ⟨P, hp, fun h => hp.not_unit (isUnit_of_dvd_one h)⟩
  exact hT U hU i (narrowPlace p) (Finset.mem_image_of_mem _ ((unitaryExtra_mem p).mpr hd))

end Manin
