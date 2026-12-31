import Manin.UnitaryTate

/-! Lemma 8.1 on the original windows, including the conjugate character.
The only analytic premises are the deleted zeta input, the global
comparisons for the two characters and the simple-pole Tauberian theorem. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

theorem unitary_cancellation_of_tate {χ : NarrowIdele K →* ℂ}
    (h : UnitaryCharacter q χ) (hz : UnitaryDeletedZeta q)
    (ht : UnitaryTate q χ) (ht' : UnitaryTate q (unitaryConj χ))
    (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0) := by
  have hχ := unitary_tate_comparison h hz ht
  have hχ' : TateComparison unitaryNorm (fun x => star (χ x))
      (fun I : PrimeToIdeal q => star (narrowIdealWeight χ I)) := by
    have he : narrowIdealWeight (q := q) (unitaryConj χ) =
        fun I => star (narrowIdealWeight χ I) := funext (unitary_weight_conj χ)
    rw [← he]
    exact unitary_tate_comparison (unitary_conj_character h) hz ht'
  obtain ⟨_, hn, _, ha, _, hne⟩ := h
  have hw : ∃ x, χ x ≠ 1 := by
    by_contra! he
    exact hne (MonoidHom.ext he)
  obtain ⟨hp, U, Z, ho, hu, hZ, hsum⟩ := hz
  exact hecke_cancellation_of_tate Module.finrank_pos ha (unitaryNorm_arch K) hw
    (fun x => (unitaryNorm_pos x).ne') ho hu hp hZ hsum (unitary_weight_norm hn) hχ hχ' hk

/-- Use the same two analytic inputs in the reverse order for the conjugate.
The complex variable in both series is s. -/
theorem unitary_cancellation {χ : NarrowIdele K →* ℂ}
    (h : UnitaryCharacter q χ) (hz : UnitaryDeletedZeta q)
    (ht : UnitaryTate q χ) (ht' : UnitaryTate q (unitaryConj χ))
    (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      atTop (𝓝 0) := by
  have he : unitaryConj (unitaryConj χ) = χ := by
    ext x
    exact star_star (χ x)
  have ht'' : UnitaryTate q (unitaryConj (unitaryConj χ)) := by rwa [he]
  refine ⟨unitary_cancellation_of_tate h hz ht ht' hk, ?_⟩
  simpa only [unitary_weight_conj] using
    unitary_cancellation_of_tate (unitary_conj_character h) hz ht' ht'' hk

/-- Application to the omitted base places. The modulus is unchanged.
The Tate specialization is needed only for this character and its conjugate. -/
theorem unitary_omitted_limits {F : Type} [Field F] [NumberField F] [Algebra F K]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (χ : NarrowIdele K →* ℂ)
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (ha : ∀ t, χ (unitaryArch K t) = 1)
    (hu : NarrowUnramified (primeModulus K S) χ) (hne : χ ≠ 1)
    (hz : UnitaryDeletedZeta (primeModulus K S))
    (ht : ∀ η, (η = χ ∨ η = unitaryConj χ) → UnitaryCharacter (primeModulus K S) η →
      UnitaryTate (primeModulus K S) η) (hk : SimplePoleTauberian) :
    let Q := primeModulus K S
    (∀ P : Ideal (𝓞 K), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
    rayResidue Q (fullZetaResidue K) = fullZetaResidue K * ∏ v ∈ S, (extensionZeta K v)⁻¹ ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      atTop (𝓝 0) := by
  have h : UnitaryCharacter (primeModulus K S) χ := ⟨hc, hn, hd, ha, hu, hne⟩
  exact ⟨dvd_primeModulus_iff K S, rayResidue_primeModulus K S _,
    unitary_cancellation h hz (ht _ (.inl rfl) h)
      (ht _ (.inr rfl) (unitary_conj_character h)) hk⟩

end Manin
