import Manin.NarrowOneMean
import Manin.NarrowOneResidue
import Manin.NarrowOneSplit

/-! Lemma 8.1 for finite-order characters in every absolute degree. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

/-- Every rational prime has a single prime above it. The deleted places
are exactly those over S, and the two limits use the same modulus. -/
theorem narrowOne_finite_limits {F : Type} [Field F] [NumberField F] [Algebra F K]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hK : Module.finrank ℚ K = 1)
    (hm : ∀ n : ℕ, NarrowMilne ((primeModulus K S) ^ n * primeModulus K S))
    (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1)
    (hu : NarrowUnramified (primeModulus K S) χ)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (hne : χ ≠ 1) :
    (∀ p : ℕ, p.Prime → ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1) ∧
    ∃ n : ℕ, let Q := (primeModulus K S) ^ n * primeModulus K S;
      (∀ P : Ideal (𝓞 K), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
      Tendsto (fun X : ℝ => ((normWindow Q X).card : ℝ) / X) atTop
        (𝓝 (fullZetaResidue K * ∏ v ∈ S, (extensionZeta K v)⁻¹)) ∧
      Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
        atTop (𝓝 0) := by
  refine ⟨fun _ hp => narrowOne_split K hK hp, ?_⟩
  obtain ⟨n, ψ, hψ, _, he⟩ := narrow_finite_descent hm χ hc hf hu hd hne
  have hC : ∀ P : Ideal (𝓞 K), Prime P → P ∣ ((primeModulus K S) ^ n).val →
      ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal := by
    intro P hP hp
    exact (dvd_primeModulus_iff K S P hP).mp (hP.dvd_of_dvd_pow hp)
  refine ⟨n, fun P hP => (dvd_largerModulus_iff hC P hP).trans
    (dvd_primeModulus_iff K S P hP), ?_, ?_⟩
  · rw [narrowOne_residue hK, ← rayResidue_largerModulus hC]
    exact tendsto_degreeOne_count hK _
  · simpa only [he] using narrowOne_character_mean hK hψ

/-- Only the higher-degree branch uses the GRS counting estimate. -/
theorem narrow_finite_limits_all {F : Type} [Field F] [NumberField F] [Algebra F K]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hg : 2 ≤ Module.finrank ℚ K → ∀ n : ℕ, NarrowGRS ((primeModulus K S) ^ n * primeModulus K S))
    (hm : ∀ n : ℕ, NarrowMilne ((primeModulus K S) ^ n * primeModulus K S))
    (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1)
    (hu : NarrowUnramified (primeModulus K S) χ)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (hne : χ ≠ 1) :
    ∃ n : ℕ, let Q := (primeModulus K S) ^ n * primeModulus K S;
      (∀ P : Ideal (𝓞 K), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
      Tendsto (fun X : ℝ => ((normWindow Q X).card : ℝ) / X) atTop
        (𝓝 (fullZetaResidue K * ∏ v ∈ S, (extensionZeta K v)⁻¹)) ∧
      Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
        atTop (𝓝 0) := by
  by_cases hK : Module.finrank ℚ K = 1
  · exact (narrowOne_finite_limits S hK hm χ hc hf hu hd hne).2
  have hn : 2 ≤ Module.finrank ℚ K := by
    have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
    omega
  exact narrow_finite_limits S hn (hg hn) hm χ hc hf hu hd hne

end Manin
