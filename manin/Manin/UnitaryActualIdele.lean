import Manin.UnitaryActualResidue
import Manin.UnitaryLiterature

/-! §3, Lemmas 3.2 and 3.3 (v1 lines 1352–1358, 1383–1438 and 1488–1518).
The labels are the active coordinates with arithmetically factored residue
characters. Each label keeps its chosen field, even if fields repeat. The
geometric identification, first-contact lifts and reciprocity are inputs.
The initial omission set already covers every conductor. A further common
enlargement for the analytic comparison preserves the original ray classes
on the surviving ideals. -/

namespace Manin

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Type} [CommGroup G]
    {Y : HeightOneSpectrum (𝓞 F) → Type} {phase : ∀ v, Y v → ℂ}
    {lifts : ∀ w : HeightOneSpectrum (𝓞 K), Set (Y (unitaryBelow F w))}
    {ρ : G →* ℂ} {χ : NarrowIdele K →* ℂ}

/-- The idèle character, including the trivial case, satisfies the hypotheses
for the analytic comparison and descends continuously to idèle classes. -/
theorem unitary_actual_idele (h : UnitaryActualResidueRay S phase lifts ρ χ) :
    Continuous χ ∧ (∀ x, ‖χ x‖ = 1) ∧ (∀ a : Kˣ, χ (narrowDiagonal K a) = 1) ∧
    (∀ t, χ (unitaryArch K t) = 1) ∧
    ∃ ξ : UnitaryClassGroup K →* ℂ, Continuous ξ ∧ (∀ z, ‖ξ z‖ = 1) ∧
      (ξ = 1 ↔ ρ = 1) ∧ ∀ x, ξ (QuotientGroup.mk x) = χ x := by
  obtain ⟨hc, hf, hd, hu, ht, _⟩ := h
  obtain ⟨m, hm, hp⟩ := hf
  have hn (x : NarrowIdele K) : ‖χ x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hp x) hm.ne'
  have ha (t : ℝ) : χ (unitaryArch K t) = 1 := by
    apply narrow_infinite_trivial χ ⟨m, hm, hp⟩ _ (unitaryArch_finite K t)
    let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
    change ∀ v, 0 < (e (e.symm (fun _ ↦ Real.exp t, fun _ ↦ (Real.exp t : ℂ)))).1 v
    rw [RingEquiv.apply_symm_apply]
    exact fun _ ↦ Real.exp_pos t
  refine ⟨hc, hn, hd, ha, ?_⟩
  by_cases he : χ = 1
  · exact ⟨1, continuous_const, fun _ ↦ norm_one, iff_of_true rfl (ht.mp he), fun x ↦ by
      rw [he]
      rfl⟩
  obtain ⟨ξ, hξ, hne, hnξ, heξ⟩ := unitaryClass_character ⟨hc, hn, hd, ha, hu, he⟩
  exact ⟨ξ, hξ, hnξ, iff_of_false hne (mt ht.mpr he), heξ⟩

omit [NumberField K] in
private theorem actual_conductor_support (q : (Ideal (𝓞 K))⁰) (n : ℕ)
    (P : Ideal (𝓞 K)) (hp : Prime P) : P ∣ (q ^ n * q).val ↔ P ∣ q.val := by
  change P ∣ q.val ^ n * q.val ↔ P ∣ q.val
  rw [hp.dvd_mul]
  exact ⟨fun hP ↦ hP.elim hp.dvd_of_dvd_pow id, Or.inr⟩

/-- The same ray modulus and character work for all further omissions.
The full conductor power has exactly the original support, including when
the exponent is zero. The surviving ideal weight is evaluated at its
original ray class. -/
theorem unitary_actual_idele_support (h : UnitaryActualResidueRay S phase lifts ρ χ) :
    ∃ n : ℕ, let q := primeModulus K S
      let C := q ^ n * q
      ∃ ψ : NarrowClass C →* ℂ, (ψ = 1 ↔ ρ = 1) ∧
        (∀ c, ψ c ^ Nat.card (NarrowClass C) = 1) ∧
        (∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ C.val ↔ unitaryBelow F w ∈ S) ∧
        ∀ U, S ⊆ U → let Q := primeModulus K U
          NarrowUnramified Q χ ∧
          ∃ hCQ : UnitaryNested C Q, ∀ I : PrimeToIdeal Q,
            narrowIdealWeight χ I = ψ (narrowClass (unitaryRestrict hCQ I)) := by
  obtain ⟨_, _, _, hu, _, n, ψ, ht, hf, hw, _⟩ := h
  let q := primeModulus K S
  let C := q ^ n * q
  have hs := actual_conductor_support q n
  have huC : NarrowUnramified C χ :=
    unitary_nested_unramified (fun P hp ↦ (hs P hp).mpr) hu
  refine ⟨n, ψ, ht, hf, fun w ↦ (hs _ w.prime).trans (unitaryBelow_dvd F w S), ?_⟩
  intro U hU
  have hCQ : UnitaryNested C (primeModulus K U) :=
    fun P hp hP ↦ unitary_modulus_mono K hU P hp ((hs P hp).mp hP)
  exact ⟨unitary_nested_unramified hCQ huC, hCQ,
    fun I ↦ (unitary_nested_weight hCQ huC I).symm.trans (hw _)⟩

/-- At any remaining degree-one prime the actual phase is the ideal
weight used in the window sum, with additive order +1 at that prime. -/
theorem unitary_actual_idele_phase (h : UnitaryActualResidueRay S phase lifts ρ χ)
    {U : Finset (HeightOneSpectrum (𝓞 F))} (hU : S ⊆ U) (P : PrimeAway (primeModulus K U))
    (hn : Ideal.absNorm (narrowPlace P).asIdeal =
      Ideal.absNorm (unitaryBelow F (narrowPlace P)).asIdeal)
    (y : Y (unitaryBelow F (narrowPlace P))) (hy : y ∈ lifts (narrowPlace P)) :
    phase (unitaryBelow F (narrowPlace P)) y = narrowIdealWeight χ (primeToIdealOfPrime P) := by
  obtain ⟨_, _, _, hu, _, n, ψ, _, _, _, hp⟩ := h
  let q := primeModulus K S
  let C := q ^ n * q
  have hd : ¬ P.val ∣ C.val := fun hP ↦ P.property.2
    (unitary_modulus_mono K hU _ P.property.1
      ((actual_conductor_support q n _ P.property.1).mp hP))
  let R : PrimeAway C := ⟨P.val, P.property.1, hd⟩
  obtain ⟨x, hx⟩ := narrow_uniformizer_exists P
  have hr : NarrowUniformizer R x := hx
  have huU := unitary_nested_unramified (unitary_modulus_mono K hU) hu
  exact ((hp R).2 hn y hy).trans (((hp R).1 x hr).symm.trans
    (unitary_weight_prime huU hx).symm)

variable {ι : Type} {E : ι → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra F (E i)] {H : ι → Type} [∀ i, CommGroup (H i)]
    {L : ∀ i (w : HeightOneSpectrum (𝓞 (E i))), Set (Y (unitaryBelow F w))}
    {σ : ∀ i, H i →* ℂ} {χs : ∀ i, NarrowIdele (E i) →* ℂ}

/-- The simultaneous windows have the deleted residue for a trivial
residue character and zero otherwise, for both weights and their conjugates. -/
theorem unitary_actual_idele_windows [Fintype ι]
    (h : ∀ i, UnitaryActualResidueRay S phase (L i) (σ i) (χs i))
    (hz : ∀ i, UnitaryVoight (E i))
    (hl : ∀ i (v : HeightOneSpectrum (𝓞 (E i))),
      IsCompact (v.adicCompletionIntegers (E i) : Set (v.adicCompletion (E i))))
    (hJ : ∀ i, UnitaryGeneralTate (E i)) (hk : UnitaryKato) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i,
      let Q := primeModulus (E i) U
      NarrowUnramified Q (χs i) ∧
      rayResidue Q (fullZetaResidue (E i)) =
        fullZetaResidue (E i) * ∏ v ∈ U, (extensionZeta (E i) v)⁻¹ ∧
      (σ i ≠ 1 → UnitaryTate Q (χs i)) ∧ UnitaryWindowResult Q (χs i) := by
  have hp := fun i ↦ unitary_actual_idele (h i)
  obtain ⟨T, hT, hw⟩ := unitary_simultaneous_of_literature F E χs
    (fun i ↦ (hp i).1) (fun i ↦ (hp i).2.1) (fun i ↦ (hp i).2.2.1)
    (fun i ↦ (hp i).2.2.2.1) hz hl hJ hk S
  refine ⟨T, hT, fun U hU i ↦ ?_⟩
  obtain ⟨hu, hr, ht, hn, he⟩ := hw U hU i
  refine ⟨hu, hr, fun hne ↦ ht (mt (h i).2.2.2.2.1.mp hne), ?_⟩
  unfold UnitaryWindowResult
  by_cases hχ : χs i = 1
  · simpa only [if_pos hχ] using he hχ
  · simpa only [if_neg hχ] using hn hχ

/-- Construct the actual labeled family from the separate geometric and
reciprocity inputs. No analytic hypotheses enter the construction. -/
theorem unitary_actual_idele_family [∀ i, Finite (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, DiscreteTopology (H i)]
    (phase : ∀ v, Y v → ℂ)
    (L : ∀ i (w : HeightOneSpectrum (𝓞 (E i))), Set (Y (unitaryBelow F w)))
    (σ : ∀ i, H i →* ℂ) (r : ∀ i, UnitaryClassGroup (E i) →* H i)
    (frob : ∀ i, HeightOneSpectrum (𝓞 (E i)) → H i)
    (hg : ∀ i, UnitaryActualResidueExtraction S phase (L i) (σ i) (frob i))
    (hr : ∀ i, UnitaryActualResidueReciprocity S (r i) (frob i))
    (hm : ∀ i (n : ℕ), NarrowMilne ((primeModulus (E i) S) ^ n * primeModulus (E i) S)) :
    ∃ χs : ∀ i, NarrowIdele (E i) →* ℂ,
      (∀ i, UnitaryActualResidueRay S phase (L i) (σ i) (χs i)) ∧
      (∀ i, Continuous (χs i) ∧ (∀ x, ‖χs i x‖ = 1) ∧
        (∀ a : (E i)ˣ, χs i (narrowDiagonal (E i) a) = 1) ∧
        (∀ t, χs i (unitaryArch (E i) t) = 1)) ∧
      ∀ U, S ⊆ U → ∀ i, NarrowUnramified (primeModulus (E i) U) (χs i) := by
  obtain ⟨χs, h⟩ := unitary_actual_residue_family phase L σ r frob hg hr hm
  refine ⟨χs, h, fun i ↦ ?_, fun U hU i ↦ ?_⟩
  · obtain ⟨hc, hn, hd, ha, _⟩ := unitary_actual_idele (h i)
    exact ⟨hc, hn, hd, ha⟩
  · exact unitary_nested_unramified (unitary_modulus_mono (E i) hU) (h i).2.2.2.1

end Manin
