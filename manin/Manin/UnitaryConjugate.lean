import Manin.UnitaryReflect
import Manin.UnitaryZeta

/-! A07. Reflect a Tate comparison in the real axis. Conjugating
both the value and the variable gives the conjugate twist at s. -/

namespace Manin

open NumberField Filter Topology
open scoped ComplexConjugate nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

theorem unitary_reflect_term (χ : NarrowIdele K →* ℂ) (x : NarrowIdele K) (s : ℂ) :
    conj (χ x * (unitaryNorm x : ℂ) ^ (conj s)) =
      unitaryConj χ x * (unitaryNorm x : ℂ) ^ s := by
  rw [map_mul, ← Complex.conj_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg (unitaryNorm_pos x).le]
    exact Real.pi_pos.ne), Complex.conj_ofReal]
  rfl

theorem unitary_reflect_tate {χ : NarrowIdele K →* ℂ} (h : UnitaryTate q χ) :
    UnitaryTate q (unitaryConj χ) := by
  obtain ⟨V, J, F, ho, hv, hj, hf, hn, he⟩ := h
  refine ⟨conj ⁻¹' V, fun s => conj (J (conj s)), fun s => conj (F (conj s)),
    ho.preimage Complex.continuous_conj, fun s hs => hv (show 1 ≤ (conj s).re from hs),
    ?_, ?_, ?_, ?_⟩
  · intro s hs h1 hN
    apply unitary_reflect_diff
    apply hj _ hs
    · intro htriv
      apply h1
      funext x
      rw [← unitary_reflect_term, show χ x * (unitaryNorm x : ℂ) ^ (conj s) = 1 from
        congrFun htriv x, map_one]
    · intro hnorm
      apply hN
      funext x
      rw [← unitary_reflect_term, show χ x * (unitaryNorm x : ℂ) ^ (conj s) =
        (unitaryNorm x : ℂ) from congrFun hnorm x, Complex.conj_ofReal]
  · intro s hs
    exact (unitary_reflect_diff (hf.differentiableAt (ho.mem_nhds hs))).differentiableWithinAt
  · intro s hs
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hn _ hs)
  · intro s hs
    dsimp only
    rw [he (conj s) hs, map_mul, Complex.conj_tsum]
    simp only [unitary_reflect_term]

theorem unitary_single_cancellation {χ : NarrowIdele K →* ℂ}
    (h : UnitaryCharacter q χ) (hz : UnitaryFullZeta K)
    (ht : UnitaryTate q χ) (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      atTop (𝓝 0) :=
  unitary_cancellation h (unitary_deleted_zeta q hz) ht (unitary_reflect_tate ht) hk

open IsDedekindDomain in
theorem unitary_omitted_single {F : Type} [Field F] [NumberField F] [Algebra F K]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (χ : NarrowIdele K →* ℂ)
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (ha : ∀ t, χ (unitaryArch K t) = 1)
    (hu : NarrowUnramified (primeModulus K S) χ) (hne : χ ≠ 1)
    (hz : UnitaryFullZeta K)
    (ht : UnitaryTate (primeModulus K S) χ) (hk : SimplePoleTauberian) :
    let Q := primeModulus K S
    (∀ P : Ideal (𝓞 K), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
    rayResidue Q (fullZetaResidue K) = fullZetaResidue K * ∏ v ∈ S, (extensionZeta K v)⁻¹ ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      atTop (𝓝 0) := by
  refine unitary_omitted_full S χ hc hn hd ha hu hne hz ?_ hk
  rintro η (rfl | rfl) _
  · exact ht
  · exact unitary_reflect_tate ht

end Manin
